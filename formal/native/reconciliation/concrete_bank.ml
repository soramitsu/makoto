(* A separate comparison using only initial register images, the function
   name and actual entry arguments. No helper call/reply log is consulted. *)
let rec equal v w =
  v==w || match v,w with
  | V_vector xs,V_vector ys ->
      List.length xs=List.length ys && List.for_all2 equal xs ys
  | _ -> eq_value v w

let seeds = Hashtbl.create 16
let read_seeds () =
  let rows = open_in "seeds.txt" in
  try while true do
    words := String.split_on_char ' ' (input_line rows) |> List.filter ((<>) "");
    let mode = take () in
    let seed = registers () in
    check (!words=[] && not (Hashtbl.mem seeds mode)) "bad initial state";
    let seed = List.fold_left (fun rs key ->
      Bindings.add (mk_id key) (V_ctor ("None",[V_unit])) rs) seed ["__GIC_Pending";"__GIC_Active"] in
    Hashtbl.add seeds mode seed
  done with End_of_file -> close_in rows

let power = function
  | [V_real x;V_int e] ->
      let n = Big_int.to_int e in
      check (n >= -1000000 && n<=1000000) "large real exponent";
      let rec raise_to a b = if b=0 then Rational.of_int 1 else
        let p = raise_to (Rational.mul a a) (b/2) in
        if b mod 2=1 then Rational.mul a p else p in
      let v = raise_to x (abs n) in
      V_real (if n>=0 then v else Rational.div (Rational.of_int 1) v)
  | _ -> failwith "power arguments"

let transactions = ref []
let memory = Hashtbl.create 256
let access op args =
  match args with
  | _::V_int width::addr::V_int length::data ->
      let base = Sail_lib.uint (coerce_bv addr) and n = Big_int.to_int length in
      check (n>0 && n<=4096 && List.length (coerce_bv addr)=Big_int.to_int width) "address";
      let at i = Big_int.add base (Big_int.of_int i) in
      begin match op,data with
      | ("read_mem#"|"read_mem_exclusive#"),[] ->
          let word = ref Big_int.zero in
          for i=n-1 downto 0 do
            let byte = Option.value (Hashtbl.find_opt memory (at i)) ~default:Big_int.zero in
            transactions := ("R",at i,byte):: !transactions;
            word := Big_int.add (Big_int.shift_left !word 8) byte
          done;
          mk_vector (Sail_lib.to_bits' (8*n,!word))
      | ("write_mem#"|"write_mem_exclusive#"),[v] ->
          check (List.length (coerce_bv v)=n*8) "write size";
          let word = ref (Sail_lib.uint (coerce_bv v)) in
          for i=0 to n-1 do
            let next = Big_int.shift_right !word 8 in
            let byte = Big_int.sub !word (Big_int.shift_left next 8) in
            transactions := ("W",at i,byte):: !transactions;
            Hashtbl.replace memory (at i) byte;
            word := next
          done;
          V_bool true
      | _ -> failwith ("memory operation "^op)
      end
  | _ -> failwith "memory arguments"

let run_bank state =
  transactions := [];
  Hashtbl.clear memory;
  let mode = take () in
  let regs = ref (Hashtbl.find seeds mode) in
  let name = take () in
  let args = count value in
  let arg = match args with [v] -> v | _ -> tuple_value args in
  let f = Bindings.find (mk_id name) (snd state).fundefs in
  let body = exp_of_fundef f arg in
  let reg key =
    match Bindings.find_opt key !regs with
    | Some v -> v
    | None -> failwith ("missing "^string_of_id key)
  in
  let rec step frame =
    incr steps;
    check (!steps<=10000000) "step limit";
    match frame with
    | Done (_,V_unit) -> "ok"
    | Done _ -> failwith "non-unit"
    | Fail (_,_,_,_,msg) -> failwith msg
    | Effect_request (_,st,_,Read_reg (key,k)) ->
        incr reads; step (k (reg (mk_id key)) st)
    | Effect_request (_,st,_,Write_reg (key,v,k)) ->
        incr writes;
        regs := Bindings.add (mk_id key) v !regs;
        step (k () st)
    | Effect_request _ -> failwith "external effect"
    | Step (_,_,Yield (Exception (V_ctor (s,_))),[]) -> s
    | Step (out,st,Yield (Call (id,vs,k)),stack)
        when List.mem (string_of_id id)
          ["read_mem#";"read_mem_exclusive#";"write_mem#";"write_mem_exclusive#"] ->
        step (Step (out,st,k (Return_ok (access (string_of_id id) vs)),stack))
    | Step (out,st,Yield (Call (id,[V_member "Unpredictable_LS64UNSUPPORTED"],k)),stack)
        when string_of_id id="ConstrainUnpredictable" ->
        step (Step (out,st,k (Return_ok (V_member "Constraint_FAULT")),stack))
    | Step (_,_,Yield (Call (id,_,_)),_) ->
        incr calls; position:=string_of_id id;
        step (eval_frame frame)
    | _ -> step (eval_frame frame) in
  let result = step (Step (lazy "",state,return body,[])) in
  position:="outcome";
  let tag = int_of_string (take ()) in
  let expected = if tag= -1 then "ok" else exception_name tag in
  check (result=expected) ("terminal "^result^" vs "^expected);
  let direct = registers () in
  let bank = registers () in
  check (!words=[]) "extra fields";
  let compare k v =
    let actual = match string_of_id k,reg k,v with
      | "TSTATE",V_record whole,V_record selected ->
          check (List.map fst (StringMap.bindings selected)=["Rt";"depth";"nPC"]) "TSTATE projection";
          V_record (StringMap.mapi (fun field _ -> StringMap.find field whole) selected)
      | _,v,_ -> v in
    if not (equal actual v) then failwith ("different "^string_of_id k) in
  Bindings.iter compare direct;
  Bindings.iter compare bank;
  result

let execute_bank (local,global) =
  (* Sail 0.19 lacks the interpreter primop for undefined_real.
     The pinned C runtime initializes that value to 0/1. *)
  let undefined = function [V_unit] -> V_real (Rational.of_int 0)
    | _ -> failwith "undefined_real arguments" in
  let neg = function [V_real v] -> V_real (Rational.neg v) | _ -> failwith "neg_real arguments" in
  let state = (local,{global with primops=StringMap.add "undefined_real" undefined (StringMap.add "real_power" power (StringMap.add "neg_real" neg global.primops))}) in
  read_seeds ();
  let io = open_out "traffic" in
  let input = open_in "bank" and output = open_out "independent" in
  let rec loop () = match input_line input with
    | exception End_of_file -> close_in input; close_out output; close_out io
    | line ->
        words := String.split_on_char ' ' line |> List.filter ((<>) "");
        let index = take () in
        calls:=0; steps:=0; reads:=0; writes:=0; position:="entry";
        let result = try run_bank state with e ->
          "FAILED "^ !position^" "^String.map (function '\n' | '\r' -> ' ' | c -> c) (Printexc.to_string e) in
        Printf.fprintf output "%s %d %d %d %d %s\n%!" index !steps !calls !reads !writes result;
        Printf.fprintf io "%s %d" index (List.length !transactions);
        List.iter (fun (op,a,b) -> Printf.fprintf io " %s %s %s" op (Big_int.to_string a) (Big_int.to_string b))
          (List.rev !transactions);
        Printf.fprintf io "\n%!";
        loop ()
  in loop ()

