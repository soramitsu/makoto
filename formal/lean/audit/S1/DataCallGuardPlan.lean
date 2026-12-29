import DataCallGuardArms

/-! Collect guarded calls in source order across preserving local
    computations and certified arms of nested control statements. A call
    that may change an index still sees the incoming fact, but its tail
    goes through the ordinary scanner. For Eq the unguarded true arm
    precedes all guarded calls in the false arm. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def isWord (p : Program) (fid i : Nat) : Bool :=
  (p.fns[fid]?).any fun f => (f.locals[i]?).any fun d => decide (d.ty = .Int .Usize)

theorem word {p : Program} {fid i : Nat} {f : Func} (ok : isWord p fid i = true)
    (here : p.fns[fid]? = some f) : Word f i := by
  simpa only [isWord,here,Option.any_some,Option.any_eq_true,decide_eq_true_eq,Word] using ok

structure Plan (p : Program) (fid : Nat) (src : Block) where
  selected : List Stmt
  extra : List Term
  before : List Block
  pending : List Block
  sound : ∀ sites, (∀ block ∈ before, Code p sites fid .plain block) →
    (∀ x ∈ selected, Covers p sites fid extra x) →
    (∀ block ∈ pending, Code p sites fid .plain block) → Code p sites fid .plain src

def ordinary (p : Program) (fid : Nat) (x : Stmt) (tail : Block) : Plan p fid (x::tail) :=
  ⟨[x],[],[],children x.kind ++ [tail],fun _ _ first rest => .ordinary (first x (.head _))
    (fun _ mem => rest _ (List.mem_append_left _ mem)) (rest _ (List.mem_append_right _ (.head _)))⟩

structure Guarded (p : Program) (fid i j : Nat) (arm : Block) where
  calls : List Stmt
  rest : Block
  sound : ∀ sites, (∀ f, p.fns[fid]? = some f → Word f i ∧ Word f j) →
    (∀ x ∈ calls, Covers p sites fid [claim i j] x) → Code p sites fid .plain rest →
    Code p sites fid (.unequal i j false) arm

def leading (p : Program) (fid i j depth : Nat) : (arm : Block) → Option (Guarded p fid i j arm)
  | ⟨.Call dst (.Fn k) xs gs,v,r⟩::tail =>
    let x : Stmt := ⟨.Call dst (.Fn k) xs gs,v,r⟩
    let last : Guarded p fid i j (x::tail) :=
      ⟨[x],tail,fun _ words hit rest => .guarded words (hit x (.head _)) rest⟩
    if ok : protects p i j dst k xs = true then
      match leading p fid i j depth tail with
      | none => some last
      | some head =>
        some ⟨x :: head.calls,head.rest,fun sites words hit rest =>
          .carry ok words (hit x (.head _)) (head.sound sites words
            (fun y mem => hit y (List.mem_cons_of_mem x mem)) rest)⟩
    else some last
  | ⟨.Let h value,_,_⟩::tail =>
    if ok : i ≠ h ∧ j ≠ h ∧ unchanged value = true then
      (leading p fid i j depth tail).map fun head =>
        ⟨head.calls,head.rest,fun sites words first rest =>
          .keep ok.1 ok.2.1 ok.2.2 (head.sound sites words first rest)⟩
    else none
  | ⟨.If (.Copy h) yes no,_,_⟩ :: tail =>
    match a : armCalls p i j depth yes, b : armCalls p i j depth no with
    | some left,some right =>
      match leading p fid i j depth tail with
      | none =>
        some ⟨left ++ right,tail,by
          intro sites words covered later
          obtain ⟨l,r⟩ := List.forall_mem_append.mp covered
          exact .forkLast (armSound a words l) (armSound b words r) later⟩
      | some next =>
        some ⟨left ++ right ++ next.calls,next.rest,by
          intro sites words covered later
          simp only [List.forall_mem_append] at covered
          exact .fork (armSound a words covered.1.1) (armSound b words covered.1.2)
            (next.sound sites words covered.2 later)⟩
    | _,_ => none
  | [] => none
  | x::tail =>
    if ok : transfers i j x.kind = true then
      match a : armFamily (armCalls p i j depth) (children x.kind) with
      | none => none
      | some calls =>
        match leading p fid i j depth tail with
        | none =>
          some ⟨calls,tail,fun _ words covered later =>
            .controlLast ok (familySound (fun scan c => armSound scan words c) a covered) later⟩
        | some next =>
          some ⟨calls ++ next.calls,next.rest,by
            intro sites words covered later
            obtain ⟨first,second⟩ := List.forall_mem_append.mp covered
            exact .control ok (familySound (fun scan c => armSound scan words c) a first)
              (next.sound sites words second later)⟩
    else none

theorem joined {p : Program} {i j fid h site depth : Nat} {span : Span}
    {yes no tail left right : Block} {next : Guarded p fid i j tail}
    (a : armCalls p i j depth yes = some left) (b : armCalls p i j depth no = some right)
    (later : leading p fid i j depth tail = some next) :
    ∃ arm, leading p fid i j depth (⟨.If (.Copy h) yes no,site,span⟩ :: tail) = some arm ∧
      arm.calls = left ++ right ++ next.calls ∧ arm.rest = next.rest := by
  simp only [leading,later]
  split
  · refine ⟨_,rfl,?_,rfl⟩
    grind
  · grind

def select (p : Program) (fid depth : Nat) : (x : Stmt) → (tail : Block) → Plan p fid (x :: tail)
  | ⟨.Let h (.Binary .Ne (.Copy i) (.Copy j)),_,_⟩,
      (⟨.If (.Copy t) yes no,_,_⟩::rest) =>
    if ok : h = t ∧ i ≠ h ∧ j ≠ h ∧ isWord p fid i = true ∧ isWord p fid j = true then
      match leading p fid i j depth yes with
      | none => ordinary p fid _ _
      | some first =>
        ⟨first.calls,[claim i j],[],[first.rest,no,rest],by
          intro sites _ covered below
          obtain ⟨rfl,left,right,a,b⟩ := ok
          simp only [List.forall_mem_cons] at below
          exact .letCompare (positive := true) left right (.split
            (first.sound sites (fun _ here => ⟨word a here,word b here⟩) covered below.1)
            below.2.1 below.2.2.1)⟩
    else ordinary p fid _ _
  | ⟨.Let h (.Binary .Eq (.Copy i) (.Copy j)),_,_⟩,
      (⟨.If (.Copy t) yes no,_,_⟩::rest) =>
    if ok : h = t ∧ i ≠ h ∧ j ≠ h ∧ isWord p fid i = true ∧ isWord p fid j = true then
      match leading p fid i j depth no with
      | none => ordinary p fid _ _
      | some first =>
        ⟨first.calls,[claim i j],[yes],[first.rest,rest],by
          intro sites prior covered below
          obtain ⟨rfl,left,right,a,b⟩ := ok
          simp only [List.forall_mem_cons] at prior below
          exact .letCompare (positive := false) left right (.split
            (first.sound sites (fun _ here => ⟨word a here,word b here⟩) covered below.1)
            prior.1 below.2.1)⟩
    else ordinary p fid _ _
  | x,tail => ordinary p fid x tail

#print axioms joined
#print axioms word
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
