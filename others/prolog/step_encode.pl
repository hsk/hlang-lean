% 操作的意味論（png_step.pl）の規則をたどって PNG を書き出す
%
%   swipl others/prolog/step_encode.pl 画素.rgba 幅 高さ 出力.png

:- use_module(library(readutil)).
:- use_module(png_step).

:- set_prolog_flag(stack_limit, 4_294_967_296).

:- initialization(main, main).

main([In, W0, H0, Out]) :-
    atom_number(W0, W), atom_number(H0, H),
    setup_call_cleanup(
        open(In, read, S, [type(binary)]),
        ( set_stream(S, encoding(octet)), read_stream_to_codes(S, Rgba) ),
        close(S)),
    once(encode(W, H, Rgba, File)),
    setup_call_cleanup(
        open(Out, write, T, [encoding(octet)]),
        format(T, "~s", [File]),
        close(T)).
main(_) :-
    halt(1).
