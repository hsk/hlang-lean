:- module(deflate_spec, [ zlib/2, codebook/2, len_code/3, dist_code/3, bits_of/4, num/4,
                          copy/4, tables/4, fixed_lengths/2, adler/4 ]).

/** <module> zlib 形式（RFC 1950）と DEFLATE（RFC 1951）の仕様（規則で書いた関係）

「生データ」と「圧縮データ」の関係を、カットも `->` も破壊的代入も使わない節で書く。
節は `Hlang/DeflateSpec.lean` の inductive の構成子に対応する。

圧縮の仕方は限定しない。ブロックの分け方、種類、一致の選び方、ハフマン符号の長さは自由。

圧縮データが与えられたときに、生データを求めるか確かめる向きで使う。
展開の途中の出力は「直近が先頭」のリストで持つ。
ビット列は 0 と 1 のリストで、送る順に並べる。
*/

:- use_module(library(lists)).
:- use_module(library(apply)).

%   zlib(生データ, 圧縮データ)
zlib(Raw, [Cmf, Flg|Rest]) :-
    Cmf /\ 15 =:= 8,
    (Cmf * 256 + Flg) mod 31 =:= 0,
    Flg /\ 32 =:= 0,
    append(Data, [A3, A2, A1, A0], Rest),
    byte_bits(Data, Bits),
    blocks(0, Bits, Padding, [], Out),
    length(Padding, P), P < 8,
    reverse(Out, Raw),
    adler(Raw, 1, 0, Sum),
    Sum =:= (A3 << 24) \/ (A2 << 16) \/ (A1 << 8) \/ A0.

adler([], S1, S2, Sum) :- Sum is (S2 << 16) \/ S1.
adler([B|Bs], S1, S2, Sum) :-
    T1 is (S1 + B) mod 65521,
    T2 is (S2 + T1) mod 65521,
    adler(Bs, T1, T2, Sum).

%   バイト列は、各バイトの下位ビットから並べたビット列
byte_bits([], []).
byte_bits([Byte|Bytes], Bits) :-
    bits_of(8, Byte, Bits, Tail),
    byte_bits(Bytes, Tail).

%   V の下位 N ビットを、下位から並べる
bits_of(0, _, Tail, Tail).
bits_of(N, V, [B|Bits], Tail) :-
    N > 0,
    B is V /\ 1,
    V1 is V >> 1,
    M is N - 1,
    bits_of(M, V1, Bits, Tail).

%   num(N, V, Bits, Rest): 下位ビットから並んだ N ビットの整数を読む
num(0, 0, Bits, Bits).
num(N, V, [B|Bits], Rest) :-
    N > 0,
    M is N - 1,
    num(M, V1, Bits, Rest),
    V is B + 2 * V1.


                 /*******************************
                 *        正準ハフマン符号      *
                 *******************************/

%   長さ Len（> 0）の符号の個数。長さ 0 は「符号なし」なので数えない
count(Lengths, Len, Count) :-
    include(==(Len), Lengths, Same),
    length(Same, Count).

%   長さ N の最初の符号（RFC 1951 の next_code）
first_code(_, 0, 0).
first_code(_, 1, 0).
first_code(Lengths, N, First) :-
    N > 1,
    M is N - 1,
    first_code(Lengths, M, First0),
    count(Lengths, M, Count),
    First is (First0 + Count) * 2.

%   符号が足りなくならない長さの組
valid_lengths(Lengths) :-
    maplist(>=(15), Lengths),
    numlist(1, 15, Ns),
    maplist(fits(Lengths), Ns).

fits(Lengths, N) :-
    first_code(Lengths, N, First),
    count(Lengths, N, Count),
    First + Count =< 1 << N.

%   codeword(長さの組, 記号, 送る順のビット列): 符号は上位ビットから送る
codeword(Lengths, S, Code) :-
    nth0(S, Lengths, L),
    L > 0, L =< 15,
    first_code(Lengths, L, First),
    length(Before, S),
    append(Before, _, Lengths),
    count(Before, L, Rank),
    V is First + Rank,
    V < 1 << L,
    bits_of(L, V, LowFirst, []),
    reverse(LowFirst, Code).

%   符号を持つ記号と、その符号語の組
codebook(Lengths, Book) :-
    valid_lengths(Lengths),
    entries(Lengths, 0, Lengths, Book).

entries([], _, _, []).
entries([L|Ls], S, Lengths, Book) :-
    L =:= 0,
    T is S + 1,
    entries(Ls, T, Lengths, Book).
entries([L|Ls], S, Lengths, [S-Code|Book]) :-
    L > 0,
    codeword(Lengths, S, Code),
    T is S + 1,
    entries(Ls, T, Lengths, Book).

%   符号語を 1 つ読む
symbol(Book, S, Bits, Rest) :-
    member(S-Code, Book),
    append(Code, Rest, Bits).


                 /*******************************
                 *          長さと距離          *
                 *******************************/

%   len_code(記号, 長さの基準, 追加ビット数)
len_code(257,3,0).   len_code(258,4,0).   len_code(259,5,0).   len_code(260,6,0).
len_code(261,7,0).   len_code(262,8,0).   len_code(263,9,0).   len_code(264,10,0).
len_code(265,11,1).  len_code(266,13,1).  len_code(267,15,1).  len_code(268,17,1).
len_code(269,19,2).  len_code(270,23,2).  len_code(271,27,2).  len_code(272,31,2).
len_code(273,35,3).  len_code(274,43,3).  len_code(275,51,3).  len_code(276,59,3).
len_code(277,67,4).  len_code(278,83,4).  len_code(279,99,4).  len_code(280,115,4).
len_code(281,131,5). len_code(282,163,5). len_code(283,195,5). len_code(284,227,5).
len_code(285,258,0).

%   dist_code(記号, 距離の基準, 追加ビット数)
dist_code(0,1,0).       dist_code(1,2,0).       dist_code(2,3,0).       dist_code(3,4,0).
dist_code(4,5,1).       dist_code(5,7,1).       dist_code(6,9,2).       dist_code(7,13,2).
dist_code(8,17,3).      dist_code(9,25,3).      dist_code(10,33,4).     dist_code(11,49,4).
dist_code(12,65,5).     dist_code(13,97,5).     dist_code(14,129,6).    dist_code(15,193,6).
dist_code(16,257,7).    dist_code(17,385,7).    dist_code(18,513,8).    dist_code(19,769,8).
dist_code(20,1025,9).   dist_code(21,1537,9).   dist_code(22,2049,10).  dist_code(23,3073,10).
dist_code(24,4097,11).  dist_code(25,6145,11).  dist_code(26,8193,12).  dist_code(27,12289,12).
dist_code(28,16385,13). dist_code(29,24577,13).

%   copy(長さ, 距離, 出力, 写した後の出力): 1 バイトずつ写す
copy(0, _, Out, Out).
copy(N, Back, Out0, Out) :-
    N > 0,
    nth1(Back, Out0, B),
    M is N - 1,
    copy(M, Back, [B|Out0], Out).


                 /*******************************
                 *        ブロックの中身        *
                 *******************************/

%   body(長さと文字の符号, 距離の符号, ビット列, 残り, 出力, 後の出力)
body(Lit, _, Bits, Rest, Out, Out) :-
    symbol(Lit, 256, Bits, Rest).
body(Lit, Dist, Bits, Rest, Out0, Out) :-
    symbol(Lit, S, Bits, Bits1),
    S < 256,
    body(Lit, Dist, Bits1, Rest, [S|Out0], Out).
body(Lit, Dist, Bits, Rest, Out0, Out) :-
    symbol(Lit, S, Bits, Bits1),
    len_code(S, Base, Extra),
    num(Extra, V, Bits1, Bits2),
    Len is Base + V,
    symbol(Dist, D, Bits2, Bits3),
    dist_code(D, DistBase, DistExtra),
    num(DistExtra, DV, Bits3, Bits4),
    Back is DistBase + DV,
    length(Out0, Size),
    Back =< Size,
    copy(Len, Back, Out0, Out1),
    body(Lit, Dist, Bits4, Rest, Out1, Out).


                 /*******************************
                 *        動的ハフマンの表      *
                 *******************************/

code_order([16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]).

tables(Lit, Dist, Bits, Rest) :-
    num(5, HLit, Bits, B1),
    num(5, HDist, B1, B2),
    num(4, HCLen, B2, B3),
    NCode is HCLen + 4,
    three_bits(NCode, Values, B3, B4),
    Zeros is 19 - NCode,
    repeat_value(Zeros, 0, Padding, []),
    append(Values, Padding, Padded),
    numlist(0, 18, Symbols),
    maplist(cl_length(Padded), Symbols, CLLengths),
    codebook(CLLengths, Book),
    NLit is HLit + 257,
    Total is NLit + HDist + 1,
    lengths(Book, Total, [], Lengths, B4, Rest),
    length(Lit, NLit),
    append(Lit, Dist, Lengths).

%   符号長の符号長は code_order の順に並び、足りない分は 0
cl_length(Padded, Symbol, Length) :-
    code_order(Order),
    nth0(I, Order, Symbol),
    nth0(I, Padded, Length).

three_bits(0, [], Bits, Bits).
three_bits(N, [V|Vs], Bits, Rest) :-
    N > 0,
    num(3, V, Bits, B1),
    M is N - 1,
    three_bits(M, Vs, B1, Rest).

repeat_value(0, _, Tail, Tail).
repeat_value(N, X, [X|L], Tail) :-
    N > 0,
    M is N - 1,
    repeat_value(M, X, L, Tail).

%   lengths(符号, 個数, 読んだ分（直近が先頭）, 結果, ビット列, 残り)
lengths(_, Total, Acc, Lengths, Bits, Bits) :-
    length(Acc, Total),
    reverse(Acc, Lengths).
lengths(Book, Total, Acc, Lengths, Bits, Rest) :-
    length(Acc, N),
    N < Total,
    symbol(Book, S, Bits, B1),
    run(S, Acc, Acc1, B1, B2),
    lengths(Book, Total, Acc1, Lengths, B2, Rest).

%   記号 0〜15 は長さそのもの。16 は直前の繰り返し、17 と 18 は 0 の繰り返し
run(S, Acc, [S|Acc], Bits, Bits) :-
    S < 16.
run(16, [P|Acc], Acc1, Bits, Rest) :-
    num(2, V, Bits, Rest),
    N is V + 3,
    repeat_value(N, P, Acc1, [P|Acc]).
run(17, Acc, Acc1, Bits, Rest) :-
    num(3, V, Bits, Rest),
    N is V + 3,
    repeat_value(N, 0, Acc1, Acc).
run(18, Acc, Acc1, Bits, Rest) :-
    num(7, V, Bits, Rest),
    N is V + 11,
    repeat_value(N, 0, Acc1, Acc).


                 /*******************************
                 *            ブロック          *
                 *******************************/

fixed_lengths(Lit, Dist) :-
    repeat_value(144, 8, Lit, T1),
    repeat_value(112, 9, T1, T2),
    repeat_value(24, 7, T2, T3),
    repeat_value(8, 8, T3, []),
    repeat_value(30, 5, Dist, []).

%   block(種類, 見出しの直後の位置, ビット列, 残り, 出力, 後の出力)
block(0, Pos, Bits, Rest, Out0, Out) :-
    append(Padding, B1, Bits),
    length(Padding, P), P < 8,
    (Pos + P) mod 8 =:= 0,
    num(16, Len, B1, B2),
    num(16, NLen, B2, B3),
    Len + NLen =:= 65535,
    stored(Len, B3, Rest, Out0, Out).
block(1, _, Bits, Rest, Out0, Out) :-
    fixed_lengths(LitLengths, DistLengths),
    codebook(LitLengths, Lit),
    codebook(DistLengths, Dist),
    body(Lit, Dist, Bits, Rest, Out0, Out).
block(2, _, Bits, Rest, Out0, Out) :-
    tables(LitLengths, DistLengths, Bits, B1),
    codebook(LitLengths, Lit),
    codebook(DistLengths, Dist),
    body(Lit, Dist, B1, Rest, Out0, Out).

stored(0, Bits, Bits, Out, Out).
stored(N, Bits, Rest, Out0, Out) :-
    N > 0,
    num(8, B, Bits, B1),
    M is N - 1,
    stored(M, B1, Rest, [B|Out0], Out).

%   blocks(先頭の位置, ビット列, 残り, 出力, 後の出力)
blocks(Pos, Bits, Rest, Out0, Out) :-
    num(1, Final, Bits, B1),
    num(2, Type, B1, B2),
    Pos1 is Pos + 3,
    block(Type, Pos1, B2, B3, Out0, Out1),
    next(Final, Pos, Bits, B3, Rest, Out1, Out).

%   最後のブロックなら終わり。そうでなければ次のブロックへ
next(1, _, _, Rest, Rest, Out, Out).
next(0, Pos, Bits, Bits1, Rest, Out0, Out) :-
    length(Bits, N0),
    length(Bits1, N1),
    Pos1 is Pos + N0 - N1,
    blocks(Pos1, Bits1, Rest, Out0, Out).
