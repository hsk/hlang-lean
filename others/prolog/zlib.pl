:- module(zlib, [ zlib_compress/2, zlib_compress/3,
                  zlib_decompress/2, zlib_decompress/3,
                  adler32/2 ]).

/** <module> zlib 形式（RFC 1950）と DEFLATE（RFC 1951）の圧縮と展開

外部ライブラリなし（library(zlib) は使わない）。バイト列は 0〜255 の整数のリスト。

* zlib_compress: LZ77（ハッシュチェーン）。ブロックごとに無圧縮・固定・動的ハフマンから短いものを選ぶ
* zlib_decompress: 3 種類のブロックすべてを展開し、Adler-32 を確かめる

壊れた入力には zlib_error(理由) を投げる。
*/

:- use_module(library(apply)).
:- use_module(library(lists)).
:- use_module(library(pairs)).
:- use_module(library(heaps)).

err(Reason) :- throw(zlib_error(Reason)).

%!  adler32(+Bytes, -Sum) is det.
adler32(Bytes, Sum) :- adler_(Bytes, 1, 0, Sum).

adler_([], S1, S2, Sum) :- Sum is (S2 << 16) \/ S1.
adler_([B|Bs], S1, S2, Sum) :-
    T1 is (S1 + B) mod 65521,
    T2 is (S2 + T1) mod 65521,
    adler_(Bs, T1, T2, Sum).

%   DEFLATE の表（RFC 1951）
len_base(b(3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258)).
len_extra(b(0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0)).
dist_base(b(1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,
            4097,6145,8193,12289,16385,24577)).
dist_extra(b(0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13)).
%   符号長の符号長を並べる順
code_order([16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]).

fixed_lit_lengths(Ls) :-
    run(144, 8, Ls, T1), run(112, 9, T1, T2), run(24, 7, T2, T3), run(8, 8, T3, []).
fixed_dist_lengths(Ls) :- run(30, 5, Ls, []).

%   run(N, X, List, Tail): X を N 個並べる
run(0, _, T, T) :- !.
run(N, X, [X|L], T) :- M is N - 1, run(M, X, L, T).


                 /*******************************
                 *          ハフマン符号          *
                 *******************************/

%   canonical(+Lengths, -Codes): 正準ハフマン符号。下位ビットから読み書きできるように反転しておく。
%   符号のない記号（長さ 0）の符号は 0。符号が足りなくなる長さの組はエラー
canonical(Lengths, Codes) :-
    numlist(1, 15, Bits),
    foldl(next_code(Lengths), Bits, Firsts, 0-0, _),
    Next =.. [n|Firsts],
    maplist(assign(Next), Lengths, Codes).

next_code(Lengths, Len, First, Code0-Count0, First-Count) :-
    First is (Code0 + Count0) << 1,
    aggregate_count(Lengths, Len, Count),
    (   First + Count > 1 << Len -> err('ハフマン符号の長さが不正') ; true ).

aggregate_count(Lengths, Len, Count) :-
    foldl([L,A0,A]>>(L =:= Len -> A is A0 + 1 ; A = A0), Lengths, 0, Count).

assign(_, 0, 0) :- !.
assign(Next, Len, Code) :-
    arg(Len, Next, C),
    D is C + 1,
    setarg(Len, Next, D),
    reverse_bits(Len, C, 0, Code).

reverse_bits(0, _, R, R) :- !.
reverse_bits(N, V, R0, R) :-
    R1 is (R0 << 1) \/ (V /\ 1),
    V1 is V >> 1,
    M is N - 1,
    reverse_bits(M, V1, R1, R).

%   復号の表 huff(Max, Table): 次の Max ビットを添字にすると、記号 * 16 + 長さ が引ける
huffman(Lengths, huff(Max, Table)) :-
    canonical(Lengths, Codes),
    max_list([1|Lengths], Max),
    Size is 1 << Max,
    functor(Table, t, Size),
    fill_table(Lengths, Codes, 0, Size, Table).

fill_table([], [], _, _, _).
fill_table([L|Ls], [C|Cs], Sym, Size, Table) :-
    (   L =:= 0
    ->  true
    ;   Entry is Sym * 16 + L,
        Step is 1 << L,
        First is C + 1,
        fill_entries(First, Step, Size, Entry, Table)
    ),
    Sym1 is Sym + 1,
    fill_table(Ls, Cs, Sym1, Size, Table).

fill_entries(I, Step, Size, E, Table) :-
    (   I =< Size
    ->  arg(I, Table, E),
        J is I + Step,
        fill_entries(J, Step, Size, E, Table)
    ;   true
    ).


                 /*******************************
                 *             展開             *
                 *******************************/

%   ビットの読み出し: br(たまったビット, その数, 残りのバイト)
fill_bits(Need, br(A0, N0, Bytes0), S) :-
    (   N0 < Need, Bytes0 = [B|Bytes]
    ->  A is A0 \/ (B << N0),
        N is N0 + 8,
        fill_bits(Need, br(A, N, Bytes), S)
    ;   S = br(A0, N0, Bytes0)
    ).

take_bits(Len, br(A0, N0, Bytes), br(A, N, Bytes)) :-
    (   Len > N0 -> err('データが途中で終わっている') ; true ),
    A is A0 >> Len,
    N is N0 - Len.

bits(Len, V, S0, S) :-
    fill_bits(Len, S0, S1),
    S1 = br(A, _, _),
    V is A /\ ((1 << Len) - 1),
    take_bits(Len, S1, S).

decode(huff(Max, Table), Sym, S0, S) :-
    fill_bits(Max, S0, S1),
    S1 = br(A, _, _),
    I is (A /\ ((1 << Max) - 1)) + 1,
    arg(I, Table, E),
    (   var(E) -> err('ハフマン符号が不正') ; true ),
    Sym is E >> 4,
    Len is E /\ 15,
    take_bits(Len, S1, S).

%!  zlib_decompress(+Bytes, -Out) is det.
%!  zlib_decompress(+Bytes, +Limit, -Out) is det.
%
%   出力が Limit バイトを超えたら失敗する代わりに zlib_error を投げる。
zlib_decompress(Z, Out) :- zlib_decompress(Z, 0x10000000, Out).

zlib_decompress(Z, Limit, Out) :-
    (   Z = [Cmf, Flg|Body], Body = [_,_,_,_|_] -> true ; err('zlib データが短すぎる') ),
    (   Cmf /\ 15 =:= 8, (Cmf * 256 + Flg) mod 31 =:= 0, Flg /\ 0x20 =:= 0
    ->  true
    ;   err('zlib ヘッダが不正')
    ),
    functor(Window, w, 32768),
    blocks(br(0, 0, Body), S, o(Window, 0, Limit, Out), o(_, _, _, [])),
    %   最後のバイトの残りのビットは捨てる
    S = br(A, N, Rest0),
    Skip is N mod 8,
    A1 is A >> Skip,
    N1 is N - Skip,
    unread(N1, A1, Rest0, Rest),
    (   Rest = [B3,B2,B1,B0|_] -> true ; err('Adler-32 がない') ),
    adler32(Out, Sum),
    (   Sum =:= (B3 << 24) \/ (B2 << 16) \/ (B1 << 8) \/ B0
    ->  true
    ;   err('Adler-32 が一致しない')
    ).

%   先読みしたバイトを戻す
unread(0, _, Rest, Rest) :- !.
unread(N, A, Rest0, [B|Rest]) :-
    B is A /\ 255,
    A1 is A >> 8,
    N1 is N - 8,
    unread(N1, A1, Rest0, Rest).

%   出力: o(直近 32K の窓, これまでのバイト数, 上限, 出力リストの続き)
emit(B, o(W, N0, Limit, [B|T]), o(W, N, Limit, T)) :-
    (   N0 >= Limit -> err('展開後のデータが大きすぎる') ; true ),
    I is (N0 /\ 32767) + 1,
    setarg(I, W, B),
    N is N0 + 1.

copy_back(0, _, O, O) :- !.
copy_back(Len, Dist, O0, O) :-
    O0 = o(W, N, _, _),
    I is ((N - Dist) /\ 32767) + 1,
    arg(I, W, B),
    emit(B, O0, O1),
    Len1 is Len - 1,
    copy_back(Len1, Dist, O1, O).

blocks(S0, S, O0, O) :-
    bits(1, Final, S0, S1),
    bits(2, Type, S1, S2),
    block(Type, S2, S3, O0, O1),
    (   Final =:= 1
    ->  S = S3, O = O1
    ;   blocks(S3, S, O1, O)
    ).

block(0, br(A, N, Rest0), S, O0, O) :-
    !,
    Skip is N mod 8,
    A1 is A >> Skip,
    N1 is N - Skip,
    unread(N1, A1, Rest0, Rest1),
    (   Rest1 = [L0,L1,C0,C1|Rest2] -> true ; err('無圧縮ブロックが途中で終わっている') ),
    Len is L0 \/ (L1 << 8),
    (   Len xor 0xffff =:= C0 \/ (C1 << 8) -> true ; err('無圧縮ブロックの長さが不正') ),
    stored(Len, Rest2, Rest, O0, O),
    S = br(0, 0, Rest).
block(1, S0, S, O0, O) :-
    !,
    fixed_lit_lengths(Ls),
    fixed_dist_lengths(Ds),
    huffman(Ls, Lit),
    huffman(Ds, Dist),
    codes(Lit, Dist, S0, S, O0, O).
block(2, S0, S, O0, O) :-
    !,
    dynamic_tables(Lit, Dist, S0, S1),
    codes(Lit, Dist, S1, S, O0, O).
block(_, _, _, _, _) :-
    err('ブロック形式が不正').

stored(0, Rest, Rest, O, O) :- !.
stored(N, [B|Bytes], Rest, O0, O) :-
    !,
    emit(B, O0, O1),
    M is N - 1,
    stored(M, Bytes, Rest, O1, O).
stored(_, [], _, _, _) :-
    err('無圧縮ブロックが途中で終わっている').

codes(Lit, Dist, S0, S, O0, O) :-
    decode(Lit, Sym, S0, S1),
    (   Sym < 256
    ->  emit(Sym, O0, O1),
        codes(Lit, Dist, S1, S, O1, O)
    ;   Sym =:= 256
    ->  S = S1, O = O0
    ;   match_length(Sym, Len, S1, S2),
        decode(Dist, DSym, S2, S3),
        match_distance(DSym, D, S3, S4),
        O0 = o(_, N, _, _),
        (   D > N -> err('距離が出力より大きい') ; true ),
        copy_back(Len, D, O0, O1),
        codes(Lit, Dist, S4, S, O1, O)
    ).

match_length(Sym, Len, S0, S) :-
    (   Sym > 285 -> err('長さの符号が不正') ; true ),
    I is Sym - 256,
    len_base(Bs), len_extra(Es),
    arg(I, Bs, Base), arg(I, Es, Extra),
    bits(Extra, V, S0, S),
    Len is Base + V.

match_distance(Sym, D, S0, S) :-
    (   Sym > 29 -> err('距離の符号が不正') ; true ),
    I is Sym + 1,
    dist_base(Bs), dist_extra(Es),
    arg(I, Bs, Base), arg(I, Es, Extra),
    bits(Extra, V, S0, S),
    D is Base + V.

dynamic_tables(Lit, Dist, S0, S) :-
    bits(5, HLit, S0, S1),
    bits(5, HDist, S1, S2),
    bits(4, HCLen, S2, S3),
    NLit is HLit + 257,
    NDist is HDist + 1,
    NCode is HCLen + 4,
    code_order(Order),
    functor(CL, c, 19),
    read_cl(NCode, Order, CL, S3, S4),
    CL =.. [c|CLLengths0],
    maplist([X]>>(var(X) -> X = 0 ; true), CLLengths0),
    huffman(CLLengths0, CLHuff),
    Total is NLit + NDist,
    read_lengths(Total, CLHuff, 0, Lengths, S4, S),
    length(LitLengths, NLit),
    append(LitLengths, DistLengths, Lengths),
    (   nth0(256, LitLengths, End), End > 0 -> true ; err('終端記号の符号がない') ),
    huffman(LitLengths, Lit),
    huffman(DistLengths, Dist).

read_cl(0, _, _, S, S) :- !.
read_cl(N, [K|Ks], CL, S0, S) :-
    bits(3, V, S0, S1),
    I is K + 1,
    arg(I, CL, V),
    M is N - 1,
    read_cl(M, Ks, CL, S1, S).

read_lengths(0, _, _, [], S, S) :- !.
read_lengths(N, H, Prev, Ls, S0, S) :-
    decode(H, Sym, S0, S1),
    (   Sym < 16
    ->  Ls = [Sym|T], M is N - 1,
        read_lengths(M, H, Sym, T, S1, S)
    ;   repeat_code(Sym, Prev, N, X, Extra, Base),
        bits(Extra, V, S1, S2),
        R is Base + V,
        (   R > N -> err('符号長の繰り返しが長すぎる') ; true ),
        run(R, X, Ls, T),
        M is N - R,
        read_lengths(M, H, X, T, S2, S)
    ).

repeat_code(16, Prev, _, Prev, 2, 3).
repeat_code(17, _, _, 0, 3, 3).
repeat_code(18, _, _, 0, 7, 11).


                 /*******************************
                 *          一致を探す          *
                 *******************************/

%   tokenize(+Bytes, -Tokens): トークンはバイト（整数）か m(長さ, 距離)
tokenize(Bytes, Tokens) :-
    string_codes(Data, Bytes),
    string_length(Data, Size),
    functor(Head, h, 32768),
    functor(Prev, p, 32768),
    zero_args(32768, Head),
    zero_args(32768, Prev),
    lz(0, lz(Data, Size, Head, Prev), Tokens).

zero_args(0, _) :- !.
zero_args(N, T) :- nb_setarg(N, T, 0), M is N - 1, zero_args(M, T).

byte_at(Data, I, B) :- J is I + 1, string_code(J, Data, B).

lz(I, LZ, Tokens) :-
    LZ = lz(Data, Size, _, _),
    (   I >= Size
    ->  Tokens = []
    ;   Max is min(258, Size - I),
        insert(I, LZ, Cand),
        (   Max >= 3
        ->  find(128, Cand, I, Max, Data, LZ, 0, Len, 0, Dist)
        ;   Len = 0, Dist = 0
        ),
        (   Len >= 3
        ->  Tokens = [m(Len, Dist)|T],
            Next is I + Len,
            First is I + 1,
            insert_range(First, Next, LZ)
        ;   byte_at(Data, I, B),
            Tokens = [B|T],
            Next is I + 1
        ),
        lz(Next, LZ, T)
    ).

%   位置 I を表に登録する。Cand は同じハッシュの直前の位置 + 1（0 はなし）
insert(I, lz(Data, Size, Head, Prev), Cand) :-
    (   I + 2 < Size
    ->  byte_at(Data, I, A),
        I1 is I + 1, byte_at(Data, I1, B),
        I2 is I + 2, byte_at(Data, I2, C),
        H is (((A * 1024) xor (B * 32) xor C) /\ 32767) + 1,
        arg(H, Head, Cand),
        P is (I /\ 32767) + 1,
        setarg(P, Prev, Cand),
        setarg(H, Head, I1)
    ;   Cand = 0
    ).

insert_range(I, End, LZ) :-
    (   I < End
    ->  insert(I, LZ, _),
        J is I + 1,
        insert_range(J, End, LZ)
    ;   true
    ).

%   候補を新しい順にたどり、一番長い一致を返す
find(Fuel, Cand, I, Max, Data, LZ, Len0, Len, Dist0, Dist) :-
    D is I - (Cand - 1),
    (   ( Fuel =:= 0 ; Cand =:= 0 ; D =:= 0 ; D > 32768 ; Len0 =:= Max )
    ->  Len = Len0, Dist = Dist0
    ;   match_len(Data, I, D, Max, 0, L),
        (   L > Len0 -> Len1 = L, Dist1 = D ; Len1 = Len0, Dist1 = Dist0 ),
        LZ = lz(_, _, _, Prev),
        P is ((Cand - 1) /\ 32767) + 1,
        arg(P, Prev, Older0),
        (   Older0 < Cand -> Older = Older0 ; Older = 0 ),
        Fuel1 is Fuel - 1,
        find(Fuel1, Older, I, Max, Data, LZ, Len1, Len, Dist1, Dist)
    ).

match_len(Data, I, D, Max, L0, L) :-
    (   L0 < Max,
        P is I + L0 + 1,
        Q is P - D,
        string_code(P, Data, B),
        string_code(Q, Data, B)
    ->  L1 is L0 + 1,
        match_len(Data, I, D, Max, L1, L)
    ;   L = L0
    ).


                 /*******************************
                 *             圧縮             *
                 *******************************/

%!  zlib_compress(+Bytes, -Out) is det.
%!  zlib_compress(+Bytes, +Mode, -Out) is det.
%
%   Mode は =best=（短いものを選ぶ）か =fixed=（固定ハフマンだけ）。
zlib_compress(Bytes, Out) :- zlib_compress(Bytes, best, Out).

zlib_compress(Bytes, Mode, [0x78, 0x9c|Body]) :-
    must_be(oneof([best, fixed]), Mode),
    tokenize(Bytes, Tokens),
    write_blocks(Tokens, Bytes, Mode, w(0, 0, Body), w(A, N, Tail0)),
    (   N =:= 0 -> Tail0 = Tail ; Tail0 = [A|Tail] ),
    adler32(Bytes, Sum),
    be32(Sum, Tail, []).

be32(V, [A,B,C,D|T], T) :-
    A is (V >> 24) /\ 255, B is (V >> 16) /\ 255,
    C is (V >> 8) /\ 255, D is V /\ 255.

%   ビットの書き込み: w(たまったビット, その数 (< 8), 出力リストの続き)
put(Value, Len, w(A0, N0, O0), W) :-
    A is A0 \/ (Value << N0),
    N is N0 + Len,
    drain(A, N, O0, W).

drain(A, N, O, W) :-
    (   N >= 8
    ->  B is A /\ 255, O = [B|T],
        A1 is A >> 8, N1 is N - 8,
        drain(A1, N1, T, W)
    ;   W = w(A, N, O)
    ).

align(w(A, N, O), W) :-
    (   N =:= 0 -> W = w(A, N, O) ; Pad is 8 - N, put(0, Pad, w(A, N, O), W) ).

%   1 ブロックのトークン数の上限
block_tokens(16384).

write_blocks(Tokens0, Bytes0, Mode, W0, W) :-
    block_tokens(Max),
    split(Max, Tokens0, Block, Tokens, 0, Covered),
    (   Tokens == [] -> Final = 1 ; Final = 0 ),
    write_block(Mode, Final, Block, Covered, Bytes0, Bytes, W0, W1),
    (   Final =:= 1
    ->  W = W1
    ;   write_blocks(Tokens, Bytes, Mode, W1, W)
    ).

%   先頭の N 個のトークンと、それが表すバイト数
split(N, [T|Ts], [T|Block], Rest, C0, C) :-
    N > 0,
    !,
    (   T = m(L, _) -> C1 is C0 + L ; C1 is C0 + 1 ),
    M is N - 1,
    split(M, Ts, Block, Rest, C1, C).
split(_, Rest, [], Rest, C, C).

skip_bytes(0, L, L) :- !.
skip_bytes(N, [_|L0], L) :- M is N - 1, skip_bytes(M, L0, L).

write_block(fixed, Final, Block, Covered, Bytes0, Bytes, W0, W) :-
    !,
    skip_bytes(Covered, Bytes0, Bytes),
    write_fixed(Final, Block, W0, W).
write_block(best, Final, Block, Covered, Bytes0, Bytes, W0, W) :-
    skip_bytes(Covered, Bytes0, Bytes),
    frequencies(Block, LitFreq, DistFreq, Extra),
    fixed_lit_lengths(FL), fixed_dist_lengths(FD),
    plus_cost(LitFreq, FL, Extra, C1), plus_cost(DistFreq, FD, C1, FixedCost0),
    FixedCost is FixedCost0 + 3,
    dynamic_header(LitFreq, DistFreq, LL, DL, Header),
    header_bits(Header, HeaderBits),
    plus_cost(LitFreq, LL, Extra, C2), plus_cost(DistFreq, DL, C2, DynCost0),
    DynCost is DynCost0 + 3 + HeaderBits,
    stored_cost(Covered, W0, StoredCost),
    (   StoredCost =< min(FixedCost, DynCost)
    ->  write_stored(Final, Covered, Bytes0, W0, W)
    ;   FixedCost =< DynCost
    ->  write_fixed(Final, Block, W0, W)
    ;   put(Final, 1, W0, W1),
        put(2, 2, W1, W2),
        write_header(Header, W2, W3),
        write_body(Block, LL, DL, W3, W)
    ).

write_fixed(Final, Block, W0, W) :-
    fixed_lit_lengths(FL), fixed_dist_lengths(FD),
    put(Final, 1, W0, W1),
    put(1, 2, W1, W2),
    write_body(Block, FL, FD, W2, W).

%   無圧縮ブロックは 65535 バイトまでなので、分けて書く
stored_cost(Size, w(_, N, _), Cost) :-
    Parts is max(1, (Size + 65534) // 65535),
    Pad is (8 - (N + 3) mod 8) mod 8,
    Cost is Size * 8 + Parts * (3 + 32) + Pad + (Parts - 1) * 5.

write_stored(Final, Size, Bytes, W0, W) :-
    Len is min(Size, 65535),
    Rest is Size - Len,
    (   Rest =:= 0 -> F = Final ; F = 0 ),
    put(F, 1, W0, W1),
    put(0, 2, W1, W2),
    align(W2, W3),
    put(Len, 16, W3, W4),
    NLen is Len xor 0xffff,
    put(NLen, 16, W4, W5),
    stored_bytes(Len, Bytes, Bytes1, W5, W6),
    (   Rest =:= 0
    ->  W = W6
    ;   write_stored(Final, Rest, Bytes1, W6, W)
    ).

stored_bytes(0, L, L, W, W) :- !.
stored_bytes(N, [B|L0], L, w(0, 0, [B|O]), W) :-
    M is N - 1,
    stored_bytes(M, L0, L, w(0, 0, O), W).

%   長さと距離の符号番号（0 始まり）
code_for(Base, V, I) :- code_for(Base, V, 1, I).

code_for(Base, V, K, I) :-
    K1 is K + 1,
    (   arg(K1, Base, B), B =< V
    ->  code_for(Base, V, K1, I)
    ;   I is K - 1
    ).

%   記号の出現回数（リスト）と、追加ビットの合計
frequencies(Block, LitFreq, DistFreq, Extra) :-
    functor(L, f, 286), zero_args(286, L),
    functor(D, f, 30), zero_args(30, D),
    foldl(count(L, D), Block, 0, Extra),
    count_symbol(L, 256),
    L =.. [f|LitFreq],
    D =.. [f|DistFreq].

count_symbol(T, S) :- I is S + 1, arg(I, T, C), C1 is C + 1, setarg(I, T, C1).

count(L, D, Token, E0, E) :-
    (   Token = m(Len, Dist)
    ->  len_base(LB), len_extra(LE), dist_base(DB), dist_extra(DE),
        code_for(LB, Len, I), code_for(DB, Dist, J),
        S is 257 + I,
        count_symbol(L, S),
        count_symbol(D, J),
        I1 is I + 1, J1 is J + 1,
        arg(I1, LE, X), arg(J1, DE, Y),
        E is E0 + X + Y
    ;   count_symbol(L, Token),
        E = E0
    ).

plus_cost([], _, C, C) :- !.
plus_cost([F|Fs], [L|Ls], C0, C) :-
    C1 is C0 + F * L,
    plus_cost(Fs, Ls, C1, C).

write_body(Block, LitLengths, DistLengths, W0, W) :-
    code_table(LitLengths, Lit),
    code_table(DistLengths, Dist),
    foldl(write_token(Lit, Dist), Block, W0, W1),
    put_symbol(Lit, 256, W1, W).

code_table(Lengths, Table) :-
    canonical(Lengths, Codes),
    pairs_keys_values(Pairs, Codes, Lengths),
    Table =.. [t|Pairs].

put_symbol(Table, S, W0, W) :-
    I is S + 1,
    arg(I, Table, Code-Len),
    put(Code, Len, W0, W).

write_token(Lit, Dist, Token, W0, W) :-
    (   Token = m(Len, D)
    ->  len_base(LB), len_extra(LE), dist_base(DB), dist_extra(DE),
        code_for(LB, Len, I), code_for(DB, D, J),
        S is 257 + I,
        put_symbol(Lit, S, W0, W1),
        I1 is I + 1, arg(I1, LB, Base), arg(I1, LE, Extra),
        V is Len - Base,
        put(V, Extra, W1, W2),
        put_symbol(Dist, J, W2, W3),
        J1 is J + 1, arg(J1, DB, DBase), arg(J1, DE, DExtra),
        DV is D - DBase,
        put(DV, DExtra, W3, W)
    ;   put_symbol(Lit, Token, W0, W)
    ).


                 /*******************************
                 *      動的ハフマンの表        *
                 *******************************/

%   code_lengths(+Freq, +Limit, -Lengths): 長さが Limit 以下の符号長。
%   超えたら出現回数をならして作り直す
code_lengths(Freq0, Limit, Lengths) :-
    at_least_two(Freq0, Freq),
    leaves(Freq, 0, Leaves),
    list_to_heap(Leaves, Heap),
    merge_heap(Heap, Tree),
    depths(Tree, 0, Depths, []),
    pairs_values(Depths, Ds),
    (   max_list(Ds, Deepest), Deepest =< Limit
    ->  keysort(Depths, Sorted),
        length(Freq, N),
        spread(0, N, Sorted, Lengths)
    ;   maplist([F,G]>>(F =:= 0 -> G = 0 ; G is F // 2 + 1), Freq, Halved),
        code_lengths(Halved, Limit, Lengths)
    ).

%   記号が 1 つ以下だと符号が完全にならないので、2 つにする
at_least_two(Freq0, Freq) :-
    include(<(0), Freq0, Used),
    length(Used, N),
    (   N >= 2
    ->  Freq = Freq0
    ;   Freq0 = [F|Fs]
    ->  (   F =:= 0
        ->  at_least_two_([1|Fs], Freq)
        ;   Fs = [_|Gs], Freq = [F,1|Gs]
        )
    ).

at_least_two_(Freq0, Freq) :- at_least_two(Freq0, Freq).

leaves([], _, []).
leaves([F|Fs], S, Ls) :-
    (   F > 0 -> Ls = [F-leaf(S)|T] ; Ls = T ),
    S1 is S + 1,
    leaves(Fs, S1, T).

merge_heap(Heap0, Tree) :-
    get_from_heap(Heap0, W1, T1, Heap1),
    (   get_from_heap(Heap1, W2, T2, Heap2)
    ->  W is W1 + W2,
        add_to_heap(Heap2, W, node(T1, T2), Heap3),
        merge_heap(Heap3, Tree)
    ;   Tree = T1
    ).

depths(leaf(S), D, [S-D|T], T).
depths(node(L, R), D, Ds, T) :-
    D1 is D + 1,
    depths(L, D1, Ds, Ds1),
    depths(R, D1, Ds1, T).

spread(N, N, _, []) :- !.
spread(I, N, Pairs0, [L|Ls]) :-
    (   Pairs0 = [I-L|Pairs] -> true ; L = 0, Pairs = Pairs0 ),
    J is I + 1,
    spread(J, N, Pairs, Ls).

%   末尾の 0 を落とす。ただし Min 個は残す
trim(Lengths, Min, Out) :-
    reverse(Lengths, R0),
    length(Lengths, N),
    drop_zeros(R0, N, Min, R),
    reverse(R, Out).

drop_zeros([0|L], N, Min, R) :-
    N > Min,
    !,
    M is N - 1,
    drop_zeros(L, M, Min, R).
drop_zeros(L, _, _, L).

%   符号長の並びを 0〜18 の記号にする。記号-r(追加ビットの値, 追加ビット数)
run_lengths([], []).
run_lengths([X|Xs], Out) :-
    same_prefix(Xs, X, 1, N, Rest),
    encode_run(X, N, Out, T),
    run_lengths(Rest, T).

same_prefix([Y|Ys], X, N0, N, Rest) :-
    Y == X,
    !,
    N1 is N0 + 1,
    same_prefix(Ys, X, N1, N, Rest).
same_prefix(Rest, _, N, N, Rest).

encode_run(0, N, [18-r(V, 7)|T0], T) :-
    N >= 11,
    !,
    R is min(N, 138), V is R - 11, M is N - R,
    encode_run(0, M, T0, T).
encode_run(0, N, [17-r(V, 3)|T], T) :-
    N >= 3,
    !,
    V is N - 3.
encode_run(X, N, [X-r(0, 0)|T0], T) :-
    X =\= 0, N >= 4,
    !,
    M is N - 1,
    encode_repeat(X, M, T0, T).
encode_run(X, N, Out, T) :-
    literals(N, X, Out, T).

encode_repeat(X, N, [16-r(V, 2)|T0], T) :-
    N >= 3,
    !,
    R is min(N, 6), V is R - 3, M is N - R,
    encode_repeat(X, M, T0, T).
encode_repeat(X, N, Out, T) :-
    literals(N, X, Out, T).

literals(0, _, T, T) :- !.
literals(N, X, [X-r(0, 0)|Out], T) :-
    M is N - 1,
    literals(M, X, Out, T).

dynamic_header(LitFreq, DistFreq, LitLengths, DistLengths,
               header(NLit, NDist, NCode, Ordered, CLLengths, Runs)) :-
    code_lengths(LitFreq, 15, LitLengths),
    code_lengths(DistFreq, 15, DistLengths),
    trim(LitLengths, 257, Lit),
    trim(DistLengths, 1, Dist),
    length(Lit, NLit),
    length(Dist, NDist),
    append(Lit, Dist, All),
    run_lengths(All, Runs),
    length(Zeros, 19), maplist(=(0), Zeros),
    CountT =.. [f|Zeros],
    pairs_keys(Runs, Symbols),
    maplist(count_symbol(CountT), Symbols),
    CountT =.. [f|CLFreq],
    code_lengths(CLFreq, 7, CLLengths),
    code_order(Order),
    maplist([K,L]>>nth0(K, CLLengths, L), Order, Ordered0),
    trim(Ordered0, 4, Ordered),
    length(Ordered, NCode).

header_bits(header(_, _, NCode, _, CLLengths, Runs), Bits) :-
    foldl({CLLengths}/[S-r(_, E),B0,B]>>(nth0(S, CLLengths, L), B is B0 + L + E), Runs, 0, B1),
    Bits is 14 + 3 * NCode + B1.

write_header(header(NLit, NDist, NCode, Ordered, CLLengths, Runs), W0, W) :-
    HLit is NLit - 257,
    HDist is NDist - 1,
    HCLen is NCode - 4,
    put(HLit, 5, W0, W1),
    put(HDist, 5, W1, W2),
    put(HCLen, 4, W2, W3),
    foldl([L,A,B]>>put(L, 3, A, B), Ordered, W3, W4),
    code_table(CLLengths, CL),
    foldl(write_run(CL), Runs, W4, W).

write_run(CL, S-r(V, E), W0, W) :-
    put_symbol(CL, S, W0, W1),
    put(V, E, W1, W).
