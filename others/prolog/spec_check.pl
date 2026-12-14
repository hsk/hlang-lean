% PNG ファイルが仕様（png_spec.pl）を満たすかを調べる
%
%   swipl others/prolog/spec_check.pl 画像.png 画素.rgba 幅 高さ
%
% 満たせば終了コード 0。zlib の層は deflate_spec.pl の規則で確かめる。

:- use_module(library(readutil)).
:- use_module(png_spec).
:- use_module(deflate_spec).

:- set_prolog_flag(stack_limit, 4_294_967_296).

:- initialization(main, main).

read_bytes(File, Bytes) :-
    setup_call_cleanup(
        open(File, read, S, [type(binary)]),
        ( set_stream(S, encoding(octet)), read_stream_to_codes(S, Bytes) ),
        close(S)).

main([PngFile, RgbaFile, W0, H0]) :-
    atom_number(W0, W), atom_number(H0, H),
    read_bytes(PngFile, File),
    read_bytes(RgbaFile, Rgba),
    (   png(zlib, W, H, Rgba, File)
    ->  writeln('仕様を満たす')
    ;   writeln('仕様を満たさない'), halt(1)
    ).
