:- module(png, [ png_decode/2, png_encode/2, crc32/2 ]).

/** <module> PNG の読み書き（外部ライブラリなし）

画像は image(幅, 高さ, Rgba)。Rgba は左上から行順に R, G, B, A を並べたバイトのリスト。

* png_decode: 全色形式・全ビット深度を 8 ビット RGBA にする。16 ビットは上位バイトだけ残す。
  インターレース（Adam7）は扱わない。
* png_encode: 8 ビット RGBA で書く。行ごとにフィルタを選び、zlib_compress で圧縮する。

壊れた入力には png_error(理由) か zlib_error(理由) を投げる。
*/

:- use_module(library(apply)).
:- use_module(library(lists)).
:- use_module(zlib).

err(Reason) :- throw(png_error(Reason)).

%   読み込む画素数の上限（壊れたファイルで巨大な確保をしないため）
max_pixels(M) :- M is 1 << 26.

signature([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]).


                 /*******************************
                 *            CRC-32            *
                 *******************************/

%   表は読み込むときに 1 回だけ作る
crc_entry(0, C, C) :- !.
crc_entry(K, C0, C) :-
    (   C0 /\ 1 =:= 1 -> C1 is 0xedb88320 xor (C0 >> 1) ; C1 is C0 >> 1 ),
    K1 is K - 1,
    crc_entry(K1, C1, C).

term_expansion(make_crc_table, crc_table(T)) :-
    numlist(0, 255, Ns),
    maplist(crc_entry(8), Ns, Cs),
    T =.. [t|Cs].

make_crc_table.

%!  crc32(+Bytes, -Crc) is det.
crc32(Bytes, Crc) :-
    crc_table(T),
    crc_(Bytes, T, 0xffffffff, C),
    Crc is C xor 0xffffffff.

crc_([], _, C, C).
crc_([B|Bs], T, C0, C) :-
    I is ((C0 xor B) /\ 255) + 1,
    arg(I, T, E),
    C1 is E xor (C0 >> 8),
    crc_(Bs, T, C1, C).


                 /*******************************
                 *           フィルタ           *
                 *******************************/

paeth(A, B, C, P) :-
    PA is abs(B - C),
    PB is abs(A - C),
    PC is abs(A + B - 2 * C),
    (   PA =< PB, PA =< PC -> P = A
    ;   PB =< PC -> P = B
    ;   P = C
    ).

%   予測値。A は左、B は上、C は左上
predict(0, _, _, _, 0).
predict(1, A, _, _, A).
predict(2, _, B, _, B).
predict(3, A, B, _, P) :- P is (A + B) >> 1.
predict(4, A, B, C, P) :- paeth(A, B, C, P).

%   行の左側にある分を、先頭に Bpp 個の 0 を足したリストで表す
shifted(Bpp, Row, Shifted) :-
    length(Zeros, Bpp),
    maplist(=(0), Zeros),
    append(Zeros, Row, Shifted).

%   フィルタを外す。復元した行 Out は、左の値の読み出し元でもある
unfilter_row(F, Line, Prior, Bpp, Out) :-
    shifted(Bpp, Out, Left),
    shifted(Bpp, Prior, UpLeft),
    unfilter_(Line, F, Left, Prior, UpLeft, Out).

unfilter_([], _, _, _, _, []).
unfilter_([X|Xs], F, [A|As], [B|Bs], [C|Cs], [V|Vs]) :-
    predict(F, A, B, C, P),
    V is (X + P) /\ 255,
    unfilter_(Xs, F, As, Bs, Cs, Vs).

filter_row(F, Row, Prior, Bpp, Out) :-
    shifted(Bpp, Row, Left),
    shifted(Bpp, Prior, UpLeft),
    filter_(Row, F, Left, Prior, UpLeft, Out).

filter_([], _, _, _, _, []).
filter_([X|Xs], F, [A|As], [B|Bs], [C|Cs], [V|Vs]) :-
    predict(F, A, B, C, P),
    V is (X - P) /\ 255,
    filter_(Xs, F, As, Bs, Cs, Vs).

%   差分を符号付きとみた絶対値の和
cost([], S, S).
cost([V|Vs], S0, S) :-
    S1 is S0 + min(V, 256 - V),
    cost(Vs, S1, S).

%   コストが最小のフィルタ。同じなら番号の小さいもの
best_filter(Row, Prior, Bpp, F, Out) :-
    maplist({Row, Prior, Bpp}/[K,c(S, K, L)]>>
            ( png:filter_row(K, Row, Prior, Bpp, L), png:cost(L, 0, S) ),
            [0,1,2,3,4], Candidates),
    min_member(c(_, F, Out), Candidates).


                 /*******************************
                 *            書き出し          *
                 *******************************/

%!  png_encode(+Image, -Bytes) is det.
png_encode(image(W, H, Rgba), File) :-
    max_pixels(Max),
    (   integer(W), integer(H), W > 0, H > 0, W * H =< Max -> true ; err('画像の大きさが範囲外') ),
    (   length(Rgba, Len), Len =:= W * H * 4 -> true ; err('画素データの長さが合わない') ),
    RowBytes is W * 4,
    length(Zero, RowBytes),
    maplist(=(0), Zero),
    filter_rows(H, RowBytes, Rgba, Zero, Raw),
    zlib_compress(Raw, Body),
    signature(Sig),
    be32(W, Header, T0),
    be32(H, T0, [8, 6, 0, 0, 0]),
    append(Sig, C1, File),
    chunk(`IHDR`, Header, C1, C2),
    chunk(`IDAT`, Body, C2, C3),
    chunk(`IEND`, [], C3, []).

filter_rows(0, _, [], _, []) :- !.
filter_rows(H, RowBytes, Data, Prior, [F|Raw]) :-
    length(Row, RowBytes),
    append(Row, Rest, Data),
    !,
    best_filter(Row, Prior, 4, F, Line),
    append(Line, Tail, Raw),
    H1 is H - 1,
    filter_rows(H1, RowBytes, Rest, Row, Tail).

be32(V, [A,B,C,D|T], T) :-
    A is (V >> 24) /\ 255, B is (V >> 16) /\ 255,
    C is (V >> 8) /\ 255, D is V /\ 255.

chunk(Type, Body, Out, Tail) :-
    length(Body, Len),
    be32(Len, Out, T0),
    append(Type, Body, Part),
    append(Part, T1, T0),
    crc32(Part, Crc),
    be32(Crc, T1, Tail).


                 /*******************************
                 *            読み込み          *
                 *******************************/

%!  png_decode(+Bytes, -Image) is det.
png_decode(File, image(W, H, Rgba)) :-
    signature(Sig),
    (   append(Sig, Body, File) -> true ; err('PNG ではない') ),
    chunks(Body, Chunks),
    (   last_of('IHDR', Chunks, Header) -> true ; err('IHDR がない') ),
    (   Header = [W3,W2,W1,W0,H3,H2,H1,H0,Depth,Color,Comp,Filter,Interlace]
    ->  true
    ;   err('IHDR の長さが不正')
    ),
    W is (W3 << 24) \/ (W2 << 16) \/ (W1 << 8) \/ W0,
    H is (H3 << 24) \/ (H2 << 16) \/ (H1 << 8) \/ H0,
    max_pixels(Max),
    (   W > 0, H > 0, W * H =< Max -> true ; err('画像の大きさが範囲外') ),
    (   format_info(Color, Channels, Depths), memberchk(Depth, Depths)
    ->  true
    ;   err('色形式とビット深度の組が不正')
    ),
    (   Comp =:= 0, Filter =:= 0 -> true ; err('圧縮方式かフィルタ方式が不正') ),
    (   Interlace =:= 0 -> true ; err('インターレースは未対応') ),
    ( last_of('PLTE', Chunks, Palette) -> true ; Palette = [] ),
    ( last_of('tRNS', Chunks, Trns) -> true ; Trns = [] ),
    findall(D, member('IDAT'-D, Chunks), Parts),
    append(Parts, Idat),
    RowBytes is (W * Channels * Depth + 7) // 8,
    Size is (RowBytes + 1) * H,
    zlib_decompress(Idat, Size, Raw),
    (   length(Raw, Size) -> true ; err('画素データが足りない') ),
    Bpp is max(1, Channels * Depth // 8),
    length(Zero, RowBytes),
    maplist(=(0), Zero),
    unfilter_rows(H, RowBytes, Bpp, Raw, Zero, Rows),
    converter(Color, Depth, Palette, Trns, Conv),
    Count is W * Channels,
    rows_rgba(Rows, Depth, Count, Conv, Rgba).

format_info(0, 1, [1,2,4,8,16]).
format_info(2, 3, [8,16]).
format_info(3, 1, [1,2,4,8]).
format_info(4, 2, [8,16]).
format_info(6, 4, [8,16]).

%   IEND まで読み、Type-Body の並びにする
chunks(Bytes, Chunks) :-
    (   Bytes = [L3,L2,L1,L0,T3,T2,T1,T0|Rest] -> true ; err('ファイルが途中で終わっている') ),
    Len is (L3 << 24) \/ (L2 << 16) \/ (L1 << 8) \/ L0,
    (   take(Len, Rest, Body, [C3,C2,C1,C0|Next]) -> true ; err('チャンクが途中で終わっている') ),
    crc32([T3,T2,T1,T0|Body], Crc),
    (   Crc =:= (C3 << 24) \/ (C2 << 16) \/ (C1 << 8) \/ C0 -> true ; err('CRC が一致しない') ),
    atom_codes(Type, [T3,T2,T1,T0]),
    (   Type == 'IEND'
    ->  Chunks = []
    ;   (   known(Type) -> true
        ;   T3 /\ 0x20 =\= 0 -> true
        ;   err('知らない必須チャンクがある')
        ),
        Chunks = [Type-Body|More],
        chunks(Next, More)
    ).

known('IHDR').
known('PLTE').
known('tRNS').
known('IDAT').

take(0, Rest, [], Rest) :- !.
take(N, [X|L], [X|Taken], Rest) :-
    M is N - 1,
    take(M, L, Taken, Rest).

last_of(Type, Chunks, Body) :-
    findall(B, member(Type-B, Chunks), Bodies),
    last(Bodies, Body).

unfilter_rows(0, _, _, [], _, []) :- !.
unfilter_rows(H, RowBytes, Bpp, [F|Raw], Prior, [Row|Rows]) :-
    (   F =< 4 -> true ; err('フィルタ番号が不正') ),
    take(RowBytes, Raw, Line, Rest),
    !,
    unfilter_row(F, Line, Prior, Bpp, Row),
    H1 is H - 1,
    unfilter_rows(H1, RowBytes, Bpp, Rest, Row, Rows).


                 /*******************************
                 *          RGBA にする         *
                 *******************************/

%   パックされた行を、Count 個の値にする
samples(8, _, Row, Row) :- !.
samples(16, Count, Row, Values) :-
    !,
    pairs16(Count, Row, Values).
samples(Depth, Count, Row, Values) :-
    unpack(Count, Depth, Row, Values).

pairs16(0, _, []) :- !.
pairs16(N, [Hi,Lo|Row], [V|Vs]) :-
    V is Hi * 256 + Lo,
    M is N - 1,
    pairs16(M, Row, Vs).

unpack(0, _, _, []) :- !.
unpack(Count, Depth, [B|Row], Values) :-
    Shift is 8 - Depth,
    unpack_byte(Count, Depth, Shift, B, Row, Values).

unpack_byte(0, _, _, _, _, []) :- !.
unpack_byte(Count, Depth, Shift, B, Row, [V|Vs]) :-
    V is (B >> Shift) /\ ((1 << Depth) - 1),
    Count1 is Count - 1,
    (   Shift > 0
    ->  Shift1 is Shift - Depth,
        unpack_byte(Count1, Depth, Shift1, B, Row, Vs)
    ;   unpack(Count1, Depth, Row, Vs)
    ).

%   converter(色形式, 深度, PLTE, tRNS, 変換の指定)
converter(0, Depth, _, Trns, gray(Depth, Key)) :-
    ( Trns = [Hi,Lo|_] -> Key is Hi * 256 + Lo ; Key = none ).
converter(2, Depth, _, Trns, rgb(Depth, Key)) :-
    (   Trns = [R1,R0,G1,G0,B1,B0|_]
    ->  R is R1 * 256 + R0, G is G1 * 256 + G0, B is B1 * 256 + B0,
        Key = k(R, G, B)
    ;   Key = none
    ).
converter(3, _, Palette, Trns, indexed(Table)) :-
    palette(Palette, Trns, Entries),
    Table =.. [p|Entries].
converter(4, Depth, _, _, gray_alpha(Depth)).
converter(6, Depth, _, _, rgba(Depth)).

palette([R,G,B|P], Trns0, [c(R,G,B,A)|Es]) :-
    !,
    ( Trns0 = [A|Trns] -> true ; A = 255, Trns = [] ),
    palette(P, Trns, Es).
palette(_, _, []).

to8(16, V, U) :- !, U is V >> 8.
to8(D, V, U) :- U is V * 255 // ((1 << D) - 1).

rows_rgba([], _, _, _, []).
rows_rgba([Row|Rows], Depth, Count, Conv, Rgba) :-
    samples(Depth, Count, Row, Values),
    pixels(Conv, Values, Rgba, Tail),
    !,
    rows_rgba(Rows, Depth, Count, Conv, Tail).

pixels(gray(D, Key), [V|Vs], [G,G,G,A|T0], T) :-
    !,
    to8(D, V, G),
    ( V == Key -> A = 0 ; A = 255 ),
    pixels(gray(D, Key), Vs, T0, T).
pixels(rgb(D, Key), [R0,G0,B0|Vs], [R,G,B,A|T0], T) :-
    !,
    to8(D, R0, R), to8(D, G0, G), to8(D, B0, B),
    ( Key == k(R0, G0, B0) -> A = 0 ; A = 255 ),
    pixels(rgb(D, Key), Vs, T0, T).
pixels(indexed(Table), [V|Vs], [R,G,B,A|T0], T) :-
    !,
    I is V + 1,
    (   arg(I, Table, c(R,G,B,A)) -> true ; err('パレット番号が範囲外') ),
    pixels(indexed(Table), Vs, T0, T).
pixels(gray_alpha(D), [V,A0|Vs], [G,G,G,A|T0], T) :-
    !,
    to8(D, V, G), to8(D, A0, A),
    pixels(gray_alpha(D), Vs, T0, T).
pixels(rgba(D), [R0,G0,B0,A0|Vs], [R,G,B,A|T0], T) :-
    !,
    to8(D, R0, R), to8(D, G0, G), to8(D, B0, B), to8(D, A0, A),
    pixels(rgba(D), Vs, T0, T).
pixels(_, [], T, T).
