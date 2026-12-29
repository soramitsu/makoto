import DataCallGuardBytes

/-! Recognize a comparison and branch with a guarded direct call.
    Skip only local computations proved to preserve both indices. Every
    mismatch falls back to ordinary traversal. Each result records its
    residual blocks in source order. For Eq the ordinary true arm
    must be scanned before the guarded call in the false arm. -/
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
  first : Stmt
  extra : List Term
  before : List Block
  pending : List Block
  sound : ∀ sites, (∀ block ∈ before, Code p sites fid .plain block) → Covers p sites fid extra first →
    (∀ block ∈ pending, Code p sites fid .plain block) → Code p sites fid .plain src

def ordinary (p : Program) (fid : Nat) (x : Stmt) (tail : Block) : Plan p fid (x::tail) :=
  ⟨x,[],[],children x.kind ++ [tail],fun _ _ first rest => .ordinary first
    (fun _ mem => rest _ (List.mem_append_left _ mem)) (rest _ (List.mem_append_right _ (.head _)))⟩

structure Guarded (p : Program) (fid i j : Nat) (arm : Block) where
  call : Stmt
  rest : Block
  sound : ∀ sites, (∀ f, p.fns[fid]? = some f → Word f i ∧ Word f j) →
    Covers p sites fid [claim i j] call → Code p sites fid .plain rest →
    Code p sites fid (.unequal i j) arm

def leading (p : Program) (fid i j : Nat) : (arm : Block) → Option (Guarded p fid i j arm)
  | ⟨.Call dst (.Fn k) xs gs,v,r⟩::tail =>
    some ⟨⟨.Call dst (.Fn k) xs gs,v,r⟩,tail,fun _ words first rest => .guarded words first rest⟩
  | ⟨.Let h value,_,_⟩::tail =>
    if ok : i ≠ h ∧ j ≠ h ∧ unchanged value = true then
      (leading p fid i j tail).map fun head =>
        ⟨head.call,head.rest,fun sites words first rest =>
          .keep ok.1 ok.2.1 ok.2.2 (head.sound sites words first rest)⟩
    else none
  | _ => none

def select (p : Program) (fid : Nat) : (x : Stmt) → (tail : Block) → Plan p fid (x :: tail)
  | ⟨.Let h (.Binary .Ne (.Copy i) (.Copy j)),_,_⟩,
      (⟨.If (.Copy t) yes no,_,_⟩::rest) =>
    if ok : h = t ∧ i ≠ h ∧ j ≠ h ∧ isWord p fid i = true ∧ isWord p fid j = true then
      match leading p fid i j yes with
      | none => ordinary p fid _ _
      | some first =>
        ⟨first.call,[claim i j],[],[first.rest,no,rest],by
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
      match leading p fid i j no with
      | none => ordinary p fid _ _
      | some first =>
        ⟨first.call,[claim i j],[yes],[first.rest,rest],by
          intro sites prior covered below
          obtain ⟨rfl,left,right,a,b⟩ := ok
          simp only [List.forall_mem_cons] at prior below
          exact .letCompare (positive := false) left right (.split
            (first.sound sites (fun _ here => ⟨word a here,word b here⟩) covered below.1)
            prior.1 below.2.1)⟩
    else ordinary p fid _ _
  | x,tail => ordinary p fid x tail

#print axioms word
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
