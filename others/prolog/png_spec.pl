:- module(png_spec, [ png/5, filter_type/1, predict/5, rows/3, zeros/2, crc/2 ]).

/** <module> 8 ビット RGBA の PNG の仕様（規則で書いた関係）

「画像」と「ファイル」の関係を、カットも破壊的代入も使わない節で書く。
節は `Hlang/PngSpec.lean` の inductive の構成子と 1 対 1 に対応する。

関係は、正しい書き出し方をすべて認める。行ごとのフィルタはどれを選んでもよく、
IDAT はいくつに分けてもよい。実装（png.pl や Png.encode）はその中の 1 つを選ぶ。

zlib の層は引数 Zlib で受け取る: call(Zlib, 生データ, 圧縮データ)。

画像とファイルの両方を与えて、関係が成り立つかを調べるのに使う（ファイルを作る向きには使わない）。
*/

:- use_module(library(lists)).

:- meta_predicate png(2, ?, ?, ?, ?).

%   png(Zlib, 幅, 高さ, RGBA のバイト列, ファイルのバイト列)
png(Zlib, W, H, Rgba, File) :-
    W > 0, H > 0, W * H =< 1 << 26,
    length(Rgba, Len), Len =:= W * H * 4,
    signature(File, F1),
    chunk(`IHDR`, Header, F1, F2),
    be32(W, Header, H1), be32(H, H1, [8, 6, 0, 0, 0]),
    idats(Z, F2, F3),
    chunk(`IEND`, [], F3, []),
    call(Zlib, Raw, Z),
    N is W * 4,
    rows(N, Rgba, Rows),
    zeros(N, Zero),
    scanlines(Rows, Zero, Raw).

signature([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a|T], T).

zeros(0, []).
zeros(N, [0|L]) :- N > 0, M is N - 1, zeros(M, L).

%   RGBA を 1 行 N バイトの行に分ける
rows(_, [], []).
rows(N, Data, [Row|Rows]) :-
    Data = [_|_],
    length(Row, N),
    append(Row, Rest, Data),
    rows(N, Rest, Rows).

%   行の列と、フィルタ後のバイト列。Prior は 1 つ上の行
scanlines([], _, []).
scanlines([Row|Rows], Prior, [F|Raw]) :-
    filter_type(F),
    Left = [0, 0, 0, 0|Row],
    UpLeft = [0, 0, 0, 0|Prior],
    line(F, Row, Left, Prior, UpLeft, Line),
    append(Line, Rest, Raw),
    scanlines(Rows, Row, Rest).

filter_type(0).
filter_type(1).
filter_type(2).
filter_type(3).
filter_type(4).

%   line(フィルタ, 行, 左, 上, 左上, 結果)
line(_, [], _, _, _, []).
line(F, [X|Xs], [A|As], [B|Bs], [C|Cs], [Y|Ys]) :-
    predict(F, A, B, C, P),
    Y is (X - P) mod 256,
    line(F, Xs, As, Bs, Cs, Ys).

predict(0, _, _, _, 0).
predict(1, A, _, _, A).
predict(2, _, B, _, B).
predict(3, A, B, _, P) :- P is (A + B) // 2.
predict(4, A, B, C, P) :- paeth(A, B, C, P).

%   a + b - c と、a, b, c との距離
distances(A, B, C, PA, PB, PC) :-
    PA is abs(B - C),
    PB is abs(A - C),
    PC is abs(A + B - 2 * C).

%   a + b - c に最も近いもの。同じ距離なら a, b, c の順
paeth(A, B, C, A) :- distances(A, B, C, PA, PB, PC), PA =< PB, PA =< PC.
paeth(A, B, C, B) :- distances(A, B, C, PA, PB, PC), ( PA > PB ; PA > PC ), PB =< PC.
paeth(A, B, C, C) :- distances(A, B, C, PA, PB, PC), ( PA > PB ; PA > PC ), PB > PC.

%   4 バイトの大きい順の整数
be32(N, [B3, B2, B1, B0|T], T) :-
    N is (B3 << 24) \/ (B2 << 16) \/ (B1 << 8) \/ B0.

%   CRC-32。1 ビットずつ進める
crc_step(C0, C) :- C0 /\ 1 =:= 0, C is C0 >> 1.
crc_step(C0, C) :- C0 /\ 1 =:= 1, C is 0xedb88320 xor (C0 >> 1).

crc_steps(0, C, C).
crc_steps(N, C0, C) :- N > 0, crc_step(C0, C1), M is N - 1, crc_steps(M, C1, C).

crc_bytes([], C, C).
crc_bytes([B|Bs], C0, C) :-
    C1 is C0 xor B,
    crc_steps(8, C1, C2),
    crc_bytes(Bs, C2, C).

crc(Bytes, Crc) :-
    crc_bytes(Bytes, 0xffffffff, C),
    Crc is C xor 0xffffffff.

%   長さ、種類、本体、CRC
chunk(Type, Body, Out, Tail) :-
    be32(Len, Out, T0),
    Len < 1 << 31,
    append(Type, T1, T0),
    length(Body, Len),
    append(Body, T2, T1),
    append(Type, Body, Part),
    crc(Part, Crc),
    be32(Crc, T2, Tail).

%   1 個以上の IDAT。本体をつなげたものが圧縮データ
idats(Z, Out, Tail) :-
    chunk(`IDAT`, Z, Out, Tail).
idats(Z, Out, Tail) :-
    chunk(`IDAT`, D, Out, Mid),
    append(D, Z1, Z),
    idats(Z1, Mid, Tail).
