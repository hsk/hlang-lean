(* test/fixtures/instructions.tsv を作る: 全命令コードを逆アセンブルして「機械語<TAB>命令」を出す *)
let fill = "\x12\x34\x56"
let prefixes = [ ""; "\xcb"; "\xed"; "\xdd"; "\xfd"; "\xdd\xcb\x05"; "\xfd\xcb\xfb" ]

let () =
  set_binary_mode_out stdout true;
  List.iter
    (fun pre ->
      for op = 0 to 255 do
        let src = pre ^ String.make 1 (Char.chr op) ^ fill in
        match Dis.dis (fun a -> Char.code src.[a]) 0 with
        | Asm.Ins ins, len ->
          let want = String.sub src 0 len in
          assert (fst (Asm.assemble [ Asm.Ins ins ]) = want);
          String.iter (fun c -> Printf.printf "%02x" (Char.code c)) want;
          Printf.printf "\t%s\n" (Asm.show_ins ins)
        | _ -> ()
      done)
    prefixes
