% test/check_codecs.py --prolog が呼ぶ道具。引数は Lean 版の codectool と同じ（GIF はない）
%
%   swipl others/prolog/codectool.pl compress       入力 出力
%   swipl others/prolog/codectool.pl compress-fixed 入力 出力
%   swipl others/prolog/codectool.pl decompress     入力 出力
%   swipl others/prolog/codectool.pl png            入力.png 出力.rgba 書き直し.png

:- use_module(library(readutil)).
:- use_module(zlib).
:- use_module(png).

:- set_prolog_flag(optimise, true).
:- set_prolog_flag(stack_limit, 4_294_967_296).

:- initialization(main, main).

read_bytes(File, Bytes) :-
    setup_call_cleanup(
        open(File, read, S, [type(binary)]),
        ( set_stream(S, encoding(octet)), read_stream_to_codes(S, Bytes) ),
        close(S)).

write_bytes(File, Bytes) :-
    setup_call_cleanup(
        open(File, write, S, [encoding(octet)]),
        format(S, "~s", [Bytes]),
        close(S)).

run([compress, In, Out]) :-
    read_bytes(In, D), zlib_compress(D, Z), write_bytes(Out, Z).
run(['compress-fixed', In, Out]) :-
    read_bytes(In, D), zlib_compress(D, fixed, Z), write_bytes(Out, Z).
run([decompress, In, Out]) :-
    read_bytes(In, Z), zlib_decompress(Z, D), write_bytes(Out, D).
run([png, In, Raw, Out]) :-
    read_bytes(In, F),
    png_decode(F, Image),
    Image = image(_, _, Rgba),
    write_bytes(Raw, Rgba),
    png_encode(Image, New),
    write_bytes(Out, New).

main(Argv) :-
    (   catch(run(Argv), E, (print_error(E), halt(1)))
    ->  true
    ;   format(user_error, "失敗しました（引数か入力が不正）~n", []),
        halt(1)
    ).

print_error(zlib_error(R)) :- !, format(user_error, "~w~n", [R]).
print_error(png_error(R)) :- !, format(user_error, "~w~n", [R]).
print_error(E) :- print_message(error, E).
