(* 使い方: asmbench ブロック数 [出力の名前]。bench/Main.lean と同じ入力を作る *)
open Asm

let seed = ref 1
let rand n =
  seed := (!seed * 1103515245 + 12345) land 0x7fffffff;
  (!seed lsr 16) mod n

let num n = I (Num n)
let at r d = M (X (r, Num d))

let random_ins () =
  match rand 16 with
  | 0 -> Ins ("ld", [ R "a"; num (rand 256) ])
  | 1 -> Ins ("ld", [ R "hl"; num (rand 30000) ])
  | 2 -> Ins ("ld", [ R "b"; M (R "hl") ])
  | 3 -> Ins ("inc", [ R "de" ])
  | 4 -> Ins ("add", [ R "a"; R "c" ])
  | 5 -> Ins ("xor", [ R "a" ])
  | 6 -> Ins ("cp", [ num (rand 256) ])
  | 7 -> Ins ("push", [ R "bc" ])
  | 8 -> Ins ("pop", [ R "af" ])
  | 9 -> Ins ("ld", [ at "ix" (rand 100); R "a" ])
  | 10 -> Ins ("bit", [ num (rand 8); at "iy" (- (rand 100)) ])
  | 11 -> Ins ("srl", [ R "h" ])
  | 12 -> Ins ("ex", [ R "de"; R "hl" ])
  | 13 -> Ins ("ldir", [])
  | 14 -> Ins ("out", [ M (num 0x99); R "a" ])
  | _ -> Ins ("sbc", [ R "hl"; R "de" ])

let ops = [| "+"; "-"; "*"; "/"; "%"; "<<"; ">>"; "&"; "|"; "^"; "=="; "!="; "<"; ">"; "<="; ">="; "&&"; "||" |]

let label i = Printf.sprintf "L%d" i

let gen blocks =
  let acc = ref [] in
  let emit l = acc := l :: !acc in
  for i = 0 to blocks - 1 do
    if i = blocks / 2 then emit (Org 0x40000000);
    emit (Label (label i));
    for _ = 1 to 12 do emit (random_ins ()) done;
    emit (Ins ("jr", [ R "nz"; I (Sym (label i)) ]));
    emit (Ins ("call", [ I (Sym (label (rand (blocks + 1)))) ]));
    emit (Ins ("ld", [ R "hl"; I (Add (Sym (label (rand (blocks + 1))), Num 3)) ]));
    emit (Ins ("jp", [ R "z"; I (Sym (label (i + 1))) ]));
    emit (Ins ("jr", [ I Here ]));
    emit (Db [ Lo (Sym (label i)); Hi (Sym (label i)); Uop ("~", Num i) ]);
    emit (Dw [ Sym (label i); Bop (ops.(rand (Array.length ops)), Sym (label i), Num (1 + rand 7)) ]);
    emit (Equ (Printf.sprintf "E%d" i, Bop ("&", Bop ("*", Sym (label i), Num 2), Num 0xffff)));
    (match rand 8 with
     | 0 -> emit (Align 4)
     | 1 -> emit (Fit 8)
     | 2 -> emit (Ds 3)
     | _ -> ())
  done;
  emit (Label (label blocks));
  emit (Ins ("ret", []));
  List.rev !acc

let () =
  let blocks = int_of_string Sys.argv.(1) in
  let t0 = Unix.gettimeofday () in
  let lines = gen blocks in
  let count = List.length lines in
  let t1 = Unix.gettimeofday () in
  let bin, syms = assemble ~org:0x4000 lines in
  let t2 = Unix.gettimeofday () in
  Printf.printf "lines=%d bytes=%d gen_ms=%.0f asm_ms=%.0f\n" count (String.length bin) ((t1 -. t0) *. 1000.) ((t2 -. t1) *. 1000.);
  if Array.length Sys.argv > 2 then begin
    let write name s =
      let oc = open_out_bin name in output_string oc s; close_out oc in
    write (Sys.argv.(2) ^ ".bin") bin;
    let rows = List.sort compare (List.map (fun (k, v) -> Printf.sprintf "%s %d\n" k v) syms) in
    write (Sys.argv.(2) ^ ".sym") (String.concat "" rows)
  end
