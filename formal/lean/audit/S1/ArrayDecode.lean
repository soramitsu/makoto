import ArraySyntax
import FlowDecode
import Owned

/-! Decode an arbitrary number of arguments, checks and arithmetic
temporaries in a call through projections of one array. Every borrowed
argument consumes the matching check in evaluation order. Distinct slots
may contain equal values. Disjointness is a separate obligation. -/
namespace Makoto.S1.ArrayCall

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def ordinary (name : String) (f : Schema.Func) : Bool :=
  f.name.modName == "main" && f.name.name == name && !f.isPublic && !f.test &&
  !f.inlineAlways && !f.clearRegisters && !f.mayDiverge && f.contractCases.isEmpty && f.traitContract.isNone &&
  f.intrinsic.isNone && f.ensures.isEmpty && f.decreases.isEmpty && f.effects.isEmpty &&
  match f.ret with | .Unit => true | _ => false

private def sourceName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun x => x.isAlphanum || x == '_'

private def input (fill : Schema.Func) (p : Schema.Param × Nat) : Option (String × Input) := do
  let (⟨i,.Value⟩,k) := p | none
  guard (i == k+1)
  let some ⟨.Source name 0,ty,false,false,_⟩ := fill.locals[i]? | none
  guard (sourceName name)
  match ty with
  | .Int .U8 => return (name,.byte)
  | .Int .Usize => return (name,.size)
  | .Box (.Int .U8) => return (name,.box)
  | _ => none

private def slots (xs : List (String × Input)) (ty : Input) : List Nat :=
  xs.zipIdx.filterMap fun ((_,k),i) => if ty == k then some (i+1) else none

private def cond (sizes : List Nat) (c : Schema.Clause) : Option Cond := do
  let ⟨⟨.Binary op ⟨.Lift ⟨.Local i,.Int .Usize,_⟩,.MathInt,_⟩ rhs,.Bool,_⟩,.Inline,_⟩ :=
    c | none
  guard (sizes.contains i)
  let strict ← match op with | .Lt => some true | .Le => some false | _ => none
  match rhs with
  | ⟨.Lift ⟨.Local j,.Int .Usize,_⟩,.MathInt,_⟩ =>
    guard (sizes.contains j)
    return ⟨strict,i,.reg j⟩
  | ⟨.Int n,.MathInt,_⟩ => return ⟨strict,i,.lit (← Owned.decimal false n)⟩
  | _ => none

-- At each site, only parameters of type usize and prior arithmetic
-- results are operands. Checked projection slots cannot be repurposed.
private def prepare (base site t : Nat) (live : List Nat) :
    List Schema.Stmt → Option (List Step × Nat × List Schema.Arg)
  | [] => none
  | s :: ss => do
    guard (s.site == site)
    let dst := base + t
    match s.kind with
    | .Call none (.Fn 5) args [] =>
      let [⟨.Return none,last,_⟩] := ss | none
      guard (last == site+1)
      return ([],t,args)
    | .RangeCheck ⟨0,[]⟩ (.Copy i) (.Copy j) a b =>
      guard (a == dst && b == dst+1 && live.contains i && live.contains j)
      let (tail,count,args) ← prepare base (site+1) (t+2) live ss
      return (.range dst i j t :: tail,count,args)
    | .BoundsCheck a (.Copy i) ⟨0,[]⟩ =>
      guard (a == dst && live.contains i)
      let (tail,count,args) ← prepare base (site+1) (t+1) live ss
      return (.index dst i t :: tail,count,args)
    | .Let a (.Binary op (.Copy i) (.Const (.Int text .Usize))) =>
      guard (a == dst && live.contains i)
      let n ← Owned.decimal false text
      let step ← match op with
        | .Add => some (Step.add dst i n t)
        | .Sub => some (Step.sub dst i n t)
        | _ => none
      let (tail,count,args) ← prepare base (site+1) (t+1) (dst :: live) ss
      return (step :: tail,count,args)
    | _ => none

private def temporaries (xs : List Schema.LocalDecl) (n : Nat) : Bool :=
  xs.length == n && xs.zipIdx.all fun
    | (⟨.Temp t,.Int .Usize,false,false,_⟩,i) => t == i
    | _ => false

private def projection (exclusive : Bool) : Schema.Place → Option Arg
  | ⟨0,[.Index i]⟩ => some (.elem exclusive i)
  | ⟨0,[.Range i j]⟩ => if j == i+1 then some (.slice exclusive i) else none
  | _ => none

private def actual (bytes boxes : List Nat) : Schema.Arg → Option Arg
  | .Value (.Copy i) => if bytes.contains i then some (.byte i) else none
  | .Value (.Move i) => if boxes.contains i then some (.box i) else none
  | .Mut p => projection true p
  | .Shared p => projection false p
  | _ => none

private def formal (put : Schema.Func) (bytes boxes : List Nat) (a : Schema.Arg × Nat) :
    Option (String × Arg) := do
  let (arg,i) := a
  let some ⟨j,mode⟩ := put.params[i]? | none
  guard (i == j)
  let some ⟨.Source name 0,ty,false,false,_⟩ := put.locals[i]? | none
  guard (sourceName name)
  let x ← actual bytes boxes arg
  match x,ty with
  | .byte _,.Int .U8 | .box _,.Box (.Int .U8) => guard (mode == .Value)
  | .elem m _,.Int .U8 | .slice m _,.Slice (.Int .U8) =>
    guard (mode == if m then .RefMut else .Ref)
  | _,_ => none
  return (name,x)

-- Compare the ordered list of check results (kind, first destination)
-- with the actual borrow list, including every repeated shared borrow.
private def used (steps : List Step) (args : List (String × Arg)) : Bool :=
  let checks := steps.filterMap fun
    | .range dst .. => some (true,dst)
    | .index dst .. => some (false,dst)
    | _ => none
  let actuals := args.filterMap fun
    | (_,.slice _ i) => some (true,i)
    | (_,.elem _ i) => some (false,i)
    | _ => none
  checks == actuals

-- Match the caller's entire set of owned inputs against the argument
-- list and the helper's consumption site. The two IDs inhabit different
-- frames. Neither an omitted move nor a second transfer is admitted.
private def consumed (boxes : List Nat) (args : List (String × Arg)) (src : Source) : Bool :=
  let moves := args.zipIdx.filterMap fun
    | ((_,.box i),k) => some (i,k)
    | _ => none
  match boxes,moves,src with
  | [],[],.value .. | [],[],.get .. => true
  | [i],[(j,k)],.drop _ owned | [i],[(j,k)],.take owned => i == j && k == owned
  | _,_,_ => false

private def slice (args : List (String × Arg)) (i : Nat) (write : Bool) : Bool :=
  match args[i]? with
  | some (_,.slice m _) => !write || m
  | _ => false

private def need (args : List (String × Arg)) : Schema.Clause → Option Nat
  | ⟨⟨.Binary .Gt ⟨.SeqLen ⟨.View ⟨.Local i,.Slice (.Int .U8),_⟩,.Seq (.Int .U8),_⟩,
       .MathInt,_⟩ ⟨.Int "0",.MathInt,_⟩,.Bool,_⟩,.Inline,_⟩ =>
    if slice args i false then some i else none
  | _ => none

-- The destination index is checked first. A slice read must use the
-- second checked slot and a separate byte temporary before the store.
private def write (args : List (String × Arg)) (temps : List Schema.LocalDecl)
    (body : List Schema.Stmt) : Option (Nat × Nat × Source) := do
  let ⟨.BoundsCheck k (.Const (.Int pos .Usize)) ⟨i,[]⟩,0,_⟩ :: rest := body | none
  guard (k == args.length && slice args i true)
  let n ← Owned.decimal false pos
  match rest with
  | [⟨.Assign ⟨a,[.Index b]⟩ (.Copy j),1,_⟩,⟨.Return none,2,_⟩] =>
    guard (temporaries temps 1 && a == i && b == k)
    let some (_,.byte _) := args[j]? | none
    return (i,n,.value j)
  | [⟨.Assign ⟨a,[.Index b]⟩ (.Copy j),1,_⟩,
     ⟨.Drop ⟨owner,[]⟩,2,_⟩,⟨.Return none,3,_⟩] =>
    guard (temporaries temps 1 && a == i && b == k)
    let some (_,.byte _) := args[j]? | none
    let some (_,.box _) := args[owner]? | none
    return (i,n,.drop j owner)
  | [⟨.Let d (.Unbox (.Move owner)),1,_⟩,
     ⟨.Assign ⟨a,[.Index b]⟩ (.Copy j),2,_⟩,⟨.Return none,3,_⟩] =>
    let [⟨.Temp 0,.Int .Usize,false,false,_⟩,⟨.Temp 1,.Int .U8,false,false,_⟩] :=
      temps | none
    guard (d == k+1 && a == i && b == k && j == d)
    let some (_,.box _) := args[owner]? | none
    return (i,n,.take owner)
  | [⟨.BoundsCheck c (.Const (.Int idx .Usize)) ⟨j,[]⟩,1,_⟩,
     ⟨.Let d (.Load ⟨r,[.Index e]⟩),2,_⟩,⟨.Assign ⟨a,[.Index b]⟩ (.Copy f),3,_⟩,
     ⟨.Return none,4,_⟩] =>
    let [⟨.Temp 0,.Int .Usize,false,false,_⟩,⟨.Temp 1,.Int .Usize,false,false,_⟩,
         ⟨.Temp 2,.Int .U8,false,false,_⟩] := temps | none
    guard (slice args j false && c == k+1 && d == k+2 && r == j && e == c &&
      a == i && b == k && f == d)
    return (i,n,.get j (← Owned.decimal false idx))
  | _ => none

private def inspect (p : Schema.Program) : Option Shape := do
  guard (p.package == "arith" && p.files == ["src/main.mkt","src/main.spec.mkt"] &&
    p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty &&
    p.lemmas.isEmpty && p.examples.isEmpty && p.entry == some 7)
  let put ← p.fns[5]?
  let fill ← p.fns[6]?
  let main ← p.fns[7]?
  guard ((p.fns.take 5).zipIdx.all fun (f,i) => Bridge.builtin i f)
  guard (Bridge.unitEntry main && ordinary "put" put && ordinary "fill" fill)
  let ⟨0,.RefMut⟩ :: tail := fill.params | none
  let ⟨.Source "p" 0,.Array (.Int .U8) n,false,false,_⟩ :: _ := fill.locals | none
  let inputs ← tail.zipIdx.mapM (input fill)
  guard (decide ("p" :: inputs.map Prod.fst).Nodup)
  let sizes := slots inputs .size
  let clauses ← fill.requires.mapM (cond sizes)
  let base := fill.params.length
  let (steps,count,actuals) ← prepare base 0 0 sizes (← fill.body)
  guard (temporaries (fill.locals.drop base) count && actuals.length == put.params.length)
  let boxes := slots inputs .box
  let args ← actuals.zipIdx.mapM (formal put (slots inputs .byte) boxes)
  guard (decide (args.map Prod.fst).Nodup && used steps args)
  let needs ← put.requires.mapM (need args)
  let (target,pos,source) ← write args (put.locals.drop args.length) (← put.body)
  guard (consumed boxes args source)
  return ⟨n,inputs,clauses,steps,args,needs,target,pos,source⟩

def interpret (p : Schema.Program) : Option Shape := do
  let c ← inspect p
  if c.Bounded ∧ p.fns.length = 8 then some c else none

def decode (j : NativeProof.CoreJson.J) : Option Shape :=
  (Schema.decode j).bind interpret

theorem bounded {p : Schema.Program} {s : Shape} (h : interpret p = some s) : s.Bounded := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp h
  split at ok
  · rename_i checked
    cases ok
    exact checked.1
  · contradiction

theorem projected {raw : Windows.CoreBytes.Bytes} {s : Shape}
    (h : Windows.CoreBytes.Projected raw decode s) :
    ∃ p, Windows.CoreBytes.Projected raw Schema.decode p ∧ interpret p = some s ∧
      p.fns.length = 8 := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨p,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨p,⟨depth,j,bytes,seen⟩,done,?_⟩
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp done
  split at ok
  · rename_i checked
    exact checked.2
  · contradiction

namespace Controls

private def span : Schema.Span := ⟨0,0,1⟩

private def prepared (root src dst site callee : Nat) (operand : String) :=
  (prepare 3 0 0 [1,2]
    [⟨.Let 3 (.Binary .Add (.Copy 2) (.Const (.Int operand .Usize))),0,span⟩,
     ⟨.RangeCheck ⟨root,[]⟩ (.Copy 1) (.Copy src) dst 5,site,span⟩,
     ⟨.Call none (.Fn callee) [.Mut ⟨0,[.Range 4 5]⟩] [],2,span⟩,
     ⟨.Return none,3,span⟩]).isSome

theorem operands :
    prepared 0 3 4 1 5 "1" = true ∧ prepared 1 3 4 1 5 "1" = false ∧
    prepared 0 4 4 1 5 "1" = false ∧ prepared 0 3 3 1 5 "1" = false ∧
    prepared 0 3 4 0 5 "1" = false ∧ prepared 0 3 4 1 6 "1" = false ∧
    prepared 0 3 4 1 5 "01" = false ∧
    actual [4] [] (.Value (.Copy 4)) = some (.byte 4) ∧
    actual [4] [] (.Value (.Copy 1)) = none ∧ actual [4] [] (.Value (.Move 4)) = none ∧
    actual [4] [] (.Shared ⟨0,[.Range 5 7]⟩) = none ∧
    actual [4] [] (.Mut ⟨1,[.Index 6]⟩) = none := by decide +kernel

private def checked (b c : Arg) :=
  used [.range 5 1 2 0,.range 7 2 3 2,.index 9 2 4]
    [("a",.slice true 5),("b",b),("x",.byte 4),("c",c)]

theorem provenance :
    checked (.slice false 7) (.elem false 9) = true ∧
    checked (.slice false 5) (.elem false 9) = false ∧
    checked (.slice false 6) (.elem false 9) = false ∧
    checked (.slice false 7) (.elem false 8) = false ∧
    checked (.slice false 7) (.slice true 9) = false ∧
    checked (.elem false 9) (.slice false 7) = false ∧
    checked (.slice false 7) (.byte 4) = false ∧
    temporaries [⟨.Temp 1,.Int .Usize,false,false,span⟩] 1 = false := by decide +kernel

private def copyByte (m : Bool) (readSlot root writeSlot src : Nat) :=
  write [("a",.slice m 5),("b",.slice false 7),("x",.byte 4)]
    [⟨.Temp 0,.Int .Usize,false,false,span⟩,⟨.Temp 1,.Int .Usize,false,false,span⟩,
     ⟨.Temp 2,.Int .U8,false,false,span⟩]
    [⟨.BoundsCheck 3 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,0,span⟩,
     ⟨.BoundsCheck 4 (.Const (.Int "0" .Usize)) ⟨1,[]⟩,1,span⟩,
     ⟨.Let 5 (.Load ⟨root,[.Index readSlot]⟩),2,span⟩,
     ⟨.Assign ⟨0,[.Index writeSlot]⟩ (.Copy src),3,span⟩,⟨.Return none,4,span⟩]

theorem stores :
    copyByte true 4 1 3 5 = some (0,0,.get 1 0) ∧
    copyByte false 4 1 3 5 = none ∧ copyByte true 3 1 3 5 = none ∧
    copyByte true 4 0 3 5 = none ∧ copyByte true 4 1 4 5 = none ∧
    copyByte true 4 1 3 2 = none := by decide +kernel

private def ownedArgs : List (String × Arg) :=
  [("a",.slice true 6),("b",.slice false 8),("x",.byte 4),("z",.box 5)]

private def dropByte (src owner : Nat) :=
  write ownedArgs [⟨.Temp 0,.Int .Usize,false,false,span⟩]
    [⟨.BoundsCheck 4 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,0,span⟩,
     ⟨.Assign ⟨0,[.Index 4]⟩ (.Copy src),1,span⟩,
     ⟨.Drop ⟨owner,[]⟩,2,span⟩,⟨.Return none,3,span⟩]

private def takeByte (owner : Schema.Operand) (src : Nat) :=
  write ownedArgs [⟨.Temp 0,.Int .Usize,false,false,span⟩,⟨.Temp 1,.Int .U8,false,false,span⟩]
    [⟨.BoundsCheck 4 (.Const (.Int "0" .Usize)) ⟨0,[]⟩,0,span⟩,
     ⟨.Let 5 (.Unbox owner),1,span⟩,
     ⟨.Assign ⟨0,[.Index 4]⟩ (.Copy src),2,span⟩,⟨.Return none,3,span⟩]

theorem ownership :
    actual [4] [5] (.Value (.Move 5)) = some (.box 5) ∧
    actual [4] [5] (.Value (.Copy 5)) = none ∧
    consumed [5] ownedArgs (.drop 2 3) = true ∧ consumed [5] ownedArgs (.take 3) = true ∧
    consumed [5] ownedArgs (.value 2) = false ∧ consumed [5] ownedArgs (.take 2) = false ∧
    consumed [5,6] ownedArgs (.take 3) = false ∧
    consumed [5] (ownedArgs ++ [("w",.box 5)]) (.take 3) = false ∧
    dropByte 2 3 = some (0,0,.drop 2 3) ∧ dropByte 3 3 = none ∧ dropByte 2 2 = none ∧
    takeByte (.Move 3) 5 = some (0,0,.take 3) ∧ takeByte (.Copy 3) 5 = none ∧
    takeByte (.Move 2) 5 = none ∧ takeByte (.Move 3) 2 = none := by decide +kernel

private def sized (n p i x y : Nat) : Shape :=
  ⟨n,[],[⟨true,1,.lit x⟩],[.add 2 1 y 0],[],[],0,p,.get 1 i⟩

theorem limits :
    (sized 65535 0 1 (2^64-1) 0).Bounded ∧
    ¬(sized 65536 0 0 1 1).Bounded ∧ ¬(sized 8 (2^64) 0 1 1).Bounded ∧
    ¬(sized 8 0 (2^64) 1 1).Bounded ∧ ¬(sized 8 0 0 (2^64) 1).Bounded ∧
    ¬(sized 8 0 0 1 (2^64)).Bounded := by decide +kernel

end Controls

end Makoto.S1.ArrayCall
