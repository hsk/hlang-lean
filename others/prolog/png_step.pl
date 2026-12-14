:- module(png_step, [ encode/4, fstep/2, lstep/2, bstep/2 ]).

/** <module> 8 ビット RGBA の PNG を書き出す手順（操作的意味論）

状態と 1 歩の遷移を、カットも `->` も破壊的代入も使わない節で書く。
節は `Hlang/PngStep.lean` の構成子に対応する。

1. fstep: 画素の行にフィルタをかけて、生データを作る
2. lstep: 生データを、そのままのバイトと「長さと距離」のトークンにする（LZ77）
3. bstep: トークンをブロックにして、ビット列を書く

どの遷移を選んでもよい。encode/4 は、画像から始めて順にたどり、ファイルを作る。
はじめに見つかる実行は、フィルタなし、一致なし、固定ハフマンの 1 ブロックになる。
ほかの実行も、後戻りすると順に現れる。
*/

:- use_module(library(lists)).
:- use_module(png_spec, [filter_type/1, predict/5, rows/3, zeros/2, crc/2]).
:- use_module(deflate_spec, [codebook/2, len_code/3, dist_code/3, bits_of/4, num/4, copy/4,
                             tables/4, fixed_lengths/2, adler/4]).


                 /*******************************
                 *          1. フィルタ         *
                 *******************************/

%   rows(残りの行, 1 つ上の行, 書いた生データ)
%   line(フィルタ, 行の残り, 左, 上, 左上, いまの行, 残りの行, 書いた生データ)
fstep(rows([Row|Rows], Prior, Out0),
      line(F, Row, [0, 0, 0, 0|Row], Prior, [0, 0, 0, 0|Prior], Row, Rows, Out)) :-
    filter_type(F),
    append(Out0, [F], Out).
fstep(line(F, [X|Xs], [A|As], [B|Bs], [C|Cs], Row, Rows, Out0),
      line(F, Xs, As, Bs, Cs, Row, Rows, Out)) :-
    predict(F, A, B, C, P),
    Y is (X - P) mod 256,
    append(Out0, [Y], Out).
fstep(line(_, [], _, _, _, Row, Rows, Out), rows(Rows, Row, Out)).


                 /*******************************
                 *           2. LZ77            *
                 *******************************/

%   lz(残りの入力, 出力済み（直近が先頭）, トークン列)

%   1 バイトをそのまま出す
lstep(lz([B|Input], Hist, Ts0), lz(Input, [B|Hist], Ts)) :-
    append(Ts0, [lit(B)], Ts).
%   過去にある並びを「長さと距離」で出す
lstep(lz(Input0, Hist0, Ts0), lz(Input, Hist, Ts)) :-
    between(3, 258, Len),
    length(Chunk, Len),
    append(Chunk, Input, Input0),
    length(Hist0, Size),
    Max is min(32768, Size),
    between(1, Max, Dist),
    copy(Len, Dist, Hist0, Hist),
    reverse(Chunk, Reversed),
    append(Reversed, Hist0, Hist),
    append(Ts0, [copy(Len, Dist)], Ts).


                 /*******************************
                 *          3. ブロック         *
                 *******************************/

%   b(モード, トークン列, 無圧縮で書く残り, 出力済み, ビット列)
%   モードは idle（切れ目）、in(文字と長さの符号, 距離の符号, 最後か)、done

%   トークン 1 つを符号で書く
bstep(b(in(Lit, Dist, Last), [lit(B)|Ts], [], Hist, Bits0),
      b(in(Lit, Dist, Last), Ts, [], [B|Hist], Bits)) :-
    member(B-Code, Lit),
    append(Bits0, Code, Bits).
bstep(b(in(Lit, Dist, Last), [copy(Len, Back)|Ts], [], Hist0, Bits0),
      b(in(Lit, Dist, Last), Ts, [], Hist, Bits)) :-
    len_code(S, Base, Extra),
    V is Len - Base, V >= 0, V < 1 << Extra,
    dist_code(D, DistBase, DistExtra),
    DV is Back - DistBase, DV >= 0, DV < 1 << DistExtra,
    member(S-Code, Lit),
    member(D-DistWord, Dist),
    length(Hist0, Size), Back =< Size,
    copy(Len, Back, Hist0, Hist),
    bits_of(Extra, V, X, []),
    bits_of(DistExtra, DV, Y, []),
    append([Bits0, Code, X, DistWord, Y], Bits).
%   終端記号を書いてブロックを閉じる
bstep(b(in(Lit, _, Last), Ts, [], Hist, Bits0), b(Mode, Ts, [], Hist, Bits)) :-
    member(256-Code, Lit),
    after(Last, Mode),
    append(Bits0, Code, Bits).
%   固定ハフマンのブロックを始める
bstep(b(idle, Ts, [], Hist, Bits0), b(in(Lit, Dist, Last), Ts, [], Hist, Bits)) :-
    last(Last),
    fixed_lengths(LitLengths, DistLengths),
    codebook(LitLengths, Lit),
    codebook(DistLengths, Dist),
    header(Last, 1, Header),
    append(Bits0, Header, Bits).
%   トークンを、無圧縮で書くバイトに変える
bstep(b(idle, Ts0, [], Hist, Bits), b(idle, Ts, Data, Hist, Bits)) :-
    Used = [_|_],
    append(Used, Ts, Ts0),
    expands(Used, Hist, Hist1),
    append(Reversed, Hist, Hist1),
    reverse(Reversed, Data).
%   無圧縮ブロックを 1 つ書く（65535 バイトまで）
bstep(b(idle, Ts, Pending, Hist0, Bits0), b(Mode, Ts, Rest, Hist, Bits)) :-
    last(Last),
    after(Last, Mode),
    append(Data, Rest, Pending),
    length(Data, Len), Len =< 65535,
    header(Last, 0, Header),
    length(Bits0, N),
    between(0, 7, P),
    (N + 3 + P) mod 8 =:= 0,
    length(Pad, P),
    maplist(=(0), Pad),
    NLen is 65535 - Len,
    bits_of(16, Len, L, []),
    bits_of(16, NLen, NL, []),
    bytes_bits(Data, DataBits),
    append([Bits0, Header, Pad, L, NL, DataBits], Bits),
    reverse(Data, Reversed),
    append(Reversed, Hist0, Hist).
%   動的ハフマンのブロックを始める。表のビット列は tables/4 が受け付けるもの。
%   書き出しの向きでは列挙になるので、最後に置く
bstep(b(idle, Ts, [], Hist, Bits0), b(in(Lit, Dist, Last), Ts, [], Hist, Bits)) :-
    last(Last),
    tables(LitLengths, DistLengths, Table, []),
    codebook(LitLengths, Lit),
    codebook(DistLengths, Dist),
    header(Last, 2, Header),
    append([Bits0, Header, Table], Bits).

last(1).
last(0).

after(0, idle).
after(1, done).

header(Last, Type, Bits) :-
    bits_of(1, Last, Bits, T),
    bits_of(2, Type, T, []).

expands([], Hist, Hist).
expands([lit(B)|Ts], Hist0, Hist) :-
    expands(Ts, [B|Hist0], Hist).
expands([copy(Len, Dist)|Ts], Hist0, Hist) :-
    copy(Len, Dist, Hist0, Hist1),
    expands(Ts, Hist1, Hist).

bytes_bits([], []).
bytes_bits([B|Bs], Bits) :-
    bits_of(8, B, Bits, Tail),
    bytes_bits(Bs, Tail).


                 /*******************************
                 *             全体             *
                 *******************************/

%   0 歩以上の遷移
fsteps(S, S).
fsteps(S0, S) :- fstep(S0, S1), fsteps(S1, S).

lsteps(S, S).
lsteps(S0, S) :- lstep(S0, S1), lsteps(S1, S).

bsteps(S, S).
bsteps(S0, S) :- bstep(S0, S1), bsteps(S1, S).

%   encode(幅, 高さ, RGBA, ファイル)
encode(W, H, Rgba, File) :-
    W > 0, H > 0, W * H =< 1 << 26,
    length(Rgba, Size), Size =:= W * H * 4,
    N is W * 4,
    rows(N, Rgba, Rows),
    zeros(N, Zero),
    fsteps(rows(Rows, Zero, []), rows([], _, Raw)),
    lsteps(lz(Raw, [], []), lz([], _, Ts)),
    bsteps(b(idle, Ts, [], [], []), b(done, [], [], _, Bits)),
    pad_bytes(Bits, Data),
    adler(Raw, 1, 0, Sum),
    be32(Sum, Adler),
    be32(W, WB),
    be32(H, HB),
    append([WB, HB, [8, 6, 0, 0, 0]], Header),
    append([[0x78, 0x9c], Data, Adler], Z),
    chunk(`IHDR`, Header, C1),
    chunk(`IDAT`, Z, C2),
    chunk(`IEND`, [], C3),
    append([[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a], C1, C2, C3], File).

%   8 の倍数まで 0 を足して、バイト列にする
pad_bytes(Bits, Data) :-
    length(Bits, N),
    between(0, 7, P),
    (N + P) mod 8 =:= 0,
    length(Pad, P),
    maplist(=(0), Pad),
    append(Bits, Pad, All),
    bytes(Data, All).

bytes([], []).
bytes([B|Bs], Bits) :-
    Bits = [_|_],
    num(8, B, Bits, Rest),
    bytes(Bs, Rest).

be32(N, [B3, B2, B1, B0]) :-
    B3 is (N >> 24) /\ 255,
    B2 is (N >> 16) /\ 255,
    B1 is (N >> 8) /\ 255,
    B0 is N /\ 255.

chunk(Type, Body, Bytes) :-
    length(Body, Len),
    be32(Len, L),
    append(Type, Body, Part),
    crc(Part, Crc),
    be32(Crc, C),
    append([L, Part, C], Bytes).
