(* Initial values are shared. After that only the two entry calls and
   arguments drive execution. In a pair the second call starts from the
   actual Sail registers and memory left by the first. *)
let image = Hashtbl.create 4096
let regs = ref Bindings.empty
let continuing = ref None

let load_image () =
  let ch = open_in "image" in
  let rec loop () = match input_line ch with
    | exception End_of_file -> close_in ch
    | line ->
        match String.split_on_char ' ' line with
        | [a;v] ->
            let key = Big_int.of_string a in
            let value = int_of_string v in
            check (value>0 && value<256 && not (Hashtbl.mem image key)) "invalid image";
            Hashtbl.add image key (Big_int.of_int value);
            loop ()
        | _ -> failwith "image row"
  in loop ()

let start () =
  let mode = take () in
  let phase = take () in
  let seed = Hashtbl.find seeds mode in
  check (Bindings.cardinal seed=1391) "seed size";
  if phase="0" then begin
    regs:=seed;
    Hashtbl.clear memory
  end else check (phase="1" && !continuing=Some mode) "missing predecessor";
  continuing:=None;
  mode,phase,seed

let complete mode phase seed result =
  position:="outcome";
  expect "end";
  let tag = int_of_string (take ()) in
  let expected = if tag= -1 then "ok" else exception_name tag in
  check (result=expected) ("terminal "^result^" vs "^expected);
  let changes = registers () in
  check (!words=[]) "extra fields";
  check (Bindings.cardinal !regs=Bindings.cardinal seed) "new register";
  Bindings.iter (fun k v ->
    check (Bindings.mem k seed && not (equal (Bindings.find k seed) v)) "invalid delta"
  ) changes;
  Bindings.iter (fun k v ->
    let goal = Option.value (Bindings.find_opt k changes) ~default:v in
    if not (equal (Bindings.find k !regs) goal) then
      failwith ("different "^string_of_id k)
  ) seed;
  if phase="0" && result="ok" then continuing:=Some mode;
  result
