(* Sail 0.19 target. Run the actual typed function body using Sail's
   interpreter. Consume a reply only after checking that the source has
   reached the same external call with the same operands and registers. *)
open Libsail
open Interactive.State
open Ast_util
open Value
open Interpreter

let check ok msg = if not ok then failwith msg
let words = ref []
let take () = match !words with
  | a::rest -> words := rest; a
  | [] -> failwith "short event"
let expect s = let t = take () in check (s=t) ("expected "^s^", saw "^t)
let rest x = String.sub x 1 (String.length x - 1)
let count f = let n = int_of_string (take ()) in List.init n (fun _ -> f ())
let bit_cache = Hashtbl.create 4096
let rec value () =
  let t = take () in
  match t.[0] with
  | 'u' -> V_unit
  | 't' -> V_bool true
  | 'f' -> V_bool false
  | 'e' -> V_member (rest t)
  | 'i' -> V_int (Big_int.of_string (rest t))
  | 'q' -> V_real (match String.split_on_char '/' (rest t) with
      | [a;b] -> Rational.div (Rational.of_big_int (Big_int.of_string a))
                   (Rational.of_big_int (Big_int.of_string b))
      | [a] -> Rational.of_big_int (Big_int.of_string a)
      | _ -> failwith "rational")
  | 'b' when Hashtbl.mem bit_cache t -> Hashtbl.find bit_cache t
  | 'b' ->
      let len,n = match String.split_on_char ':' (rest t) with
        | [len;n] -> int_of_string len,Big_int.of_string ("0x"^n)
        | _ -> failwith "bad bit vector"
      in
      check (len>0 && len<=1048576) "invalid bit width";
      let w = len in
      let bits = Sail_lib.to_bits' (w,n) in
      check (Big_int.equal (Sail_lib.uint bits) n) "bit vector outside width";
      let v = mk_vector bits in
      Hashtbl.add bit_cache t v; v
  | 'v' -> V_vector (List.rev (List.init (int_of_string (rest t)) (fun _ -> value ())))
  | 'p' -> V_tuple (List.init (int_of_string (rest t)) (fun _ -> value ()))
  | 'r' ->
      let fields = List.init (int_of_string (rest t))
        (fun _ -> let n = take () in n,value ()) in
      V_record (StringMap.of_seq (List.to_seq fields))
  | _ -> failwith ("value "^t)

let same field v w =
  let ok = eq_value v w in
  if not ok then failwith (field^" got "^string_of_value v^" expected "^string_of_value w)

let registers () =
  let rec read reg =
    match take () with
    | "." -> reg
    | "reg" ->
        let k = mk_id (take ()) in
        let v = value () in
        check (not (Bindings.mem k reg)) "duplicate register";
        read (Bindings.add k v reg)
    | x -> failwith ("expected register, saw "^x)
  in read Bindings.empty

let compare_regs regs =
  let expected = registers () in
  check (Bindings.cardinal regs=Bindings.cardinal expected) "register set";
  Bindings.iter (fun k v -> same (string_of_id k) v (Bindings.find k expected)) regs

let exception_name = function
  | 1 -> "Error_ExceptionTaken"
  | 6 -> "Error_Undefined"
  | 7 -> "Error_Unpredictable"
  | _ -> failwith "unsupported exception"

let calls = ref 0
let steps = ref 0
let reads = ref 0
let writes = ref 0
let position = ref ""
let helpers = Hashtbl.create 512
let run state =
  let funname = take () in
  let args = count value in
  let regs = ref (registers ()) in
  let event = ref None in
  let fault = ref "" in
  let finish outcome =
    expect "end";
    let kind = int_of_string (take ()) in
    let expected = if kind= -1 then "ok" else exception_name kind in
    check (outcome=expected) ("terminal "^outcome^" vs "^expected);
    compare_regs !regs;
    check (!words=[]) "trailing events";
    outcome
  in
  let rec step frame =
    incr steps;
    check (!steps<=3000000) "step limit";
    match frame with
    | Done (_,V_unit) -> finish "ok"
    | Done (_,v) -> failwith ("non-unit "^string_of_value v)
    | Fail (_,_,_,_,msg) -> failwith msg
    | Effect_request (_,st,_,Read_reg (key,k)) ->
        incr reads;
        let v = match Bindings.find_opt (mk_id key) !regs with
          | Some v -> v | None -> failwith ("register "^key) in
        step (k v st)
    | Effect_request (_,st,_,Write_reg (key,v,k)) ->
        incr writes;
        check (Bindings.mem (mk_id key) !regs) ("write "^key);
        regs := Bindings.add (mk_id key) v !regs;
        step (k () st)
    | Effect_request _ -> failwith "unhandled effect"
    | Step (_,_,Yield (Exception (V_ctor (s,_))),[]) -> finish s
    (* The C optimizer folds the constant architectural zero-register
       read in both PAC branches. Execute this call in Sail, including
       its assertions and Zeros, then check the actual outer argument. *)
    | Step (_,_,Yield (Call (id,[V_int n;V_int w],_)),[])
      when funname="execute_aarch64_instrs_memory_single_general_immediate_signed_pac"
        && string_of_id id="X_read" && Big_int.equal n (Big_int.of_int 31)
        && Big_int.equal w (Big_int.of_int 64) -> step (eval_frame frame)
    | Step (out,st,Yield (Call (id,vs,k)),[]) when Hashtbl.mem helpers (string_of_id id) ->
        let key = string_of_id id in
        position := key;
        compare_regs !regs;
        expect "call"; expect key;
        let actual = count value in
        List.iteri (fun j (v,w) -> same (key^"."^string_of_int j) v w) (List.combine vs actual);
        incr calls;
        let reply = match !words with
          | "fault"::tail -> words:=tail; fault:=exception_name (int_of_string (take ())); event:=Some key; None
          | _ -> Some (value ()) in
        regs := registers ();
        let result = match reply with
          | Some v -> Return_ok v
          | None ->
              let tag = !fault in
              Return_exception (V_ctor (tag,[V_unit])) in
        step (Step (out,st,k result,[]))
    | Step (_,_,Yield (Call (id,_,_)),_) ->
        position := string_of_id id;
        step (eval_frame frame)
    | _ -> step (eval_frame frame)
  in
  let arg = match args with [v] -> v | _ -> tuple_value args in
  let f = Bindings.find (mk_id funname) (snd state).fundefs in
  let body = exp_of_fundef f arg in
  let terminal = step (Step (lazy "",state,return body,[])) in
  terminal^(match !event with Some k -> " "^k | None -> " -")

let execute state =
  let input = open_in "helpers" in
  (try while true do Hashtbl.add helpers (input_line input) () done with End_of_file -> close_in input);
  let input = open_in "events" and output = open_out "verdicts" in
  let rec loop () = match input_line input with
    | exception End_of_file -> close_in input; close_out output
    | line ->
        words := String.split_on_char ' ' line |> List.filter ((<>) "");
        let index = take () in
        calls:=0; steps:=0; reads:=0; writes:=0; position:="entry";
        let result = try run state with e ->
          "FAILED "^ !position^" "^String.map (function '\n' | '\r' -> ' ' | c -> c) (Printexc.to_string e) in
        Printf.fprintf output "%s %d %d %d %d %s\n%!" index !steps !calls !reads !writes result;
        loop ()
  in loop ()

let driver _ {ast;env;_} =
  let state = initial_state ~registers:false ~undef_registers:false ast env !Value.primops in
  execute state

let _ = Target.register ~name:"concrete" ~rewrites:Rewrites.rewrites_interpreter driver
