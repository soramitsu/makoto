import DataCallGuardBytes

/-! Recognize an adjacent comparison, branch and direct call. Every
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

def select (p : Program) (fid : Nat) : (x : Stmt) → (tail : Block) → Plan p fid (x :: tail)
  | ⟨.Let h (.Binary .Ne (.Copy i) (.Copy j)),_,_⟩,
      (⟨.If (.Copy t) (⟨.Call dst (.Fn k) xs gs,v,r⟩::yes) no,_,_⟩::rest) =>
    if ok : h = t ∧ i ≠ h ∧ j ≠ h ∧ isWord p fid i = true ∧ isWord p fid j = true then
      ⟨⟨.Call dst (.Fn k) xs gs,v,r⟩,[claim i j],[],[yes,no,rest],by
        intro sites _ first below
        obtain ⟨rfl,left,right,a,b⟩ := ok
        simp only [List.forall_mem_cons] at below
        exact .letCompare (positive := true) left right (.split
          (.guarded (fun _ here => ⟨word a here,word b here⟩) first below.1)
          below.2.1 below.2.2.1)⟩
    else ordinary p fid _ _
  | ⟨.Let h (.Binary .Eq (.Copy i) (.Copy j)),_,_⟩,
      (⟨.If (.Copy t) yes (⟨.Call dst (.Fn k) xs gs,v,r⟩::no),_,_⟩::rest) =>
    if ok : h = t ∧ i ≠ h ∧ j ≠ h ∧ isWord p fid i = true ∧ isWord p fid j = true then
      ⟨⟨.Call dst (.Fn k) xs gs,v,r⟩,[claim i j],[yes],[no,rest],by
        intro sites prior first below
        obtain ⟨rfl,left,right,a,b⟩ := ok
        simp only [List.forall_mem_cons] at prior below
        exact .letCompare (positive := false) left right (.split
          (.guarded (fun _ here => ⟨word a here,word b here⟩) first below.1)
          prior.1 below.2.1)⟩
    else ordinary p fid _ _
  | x,tail => ordinary p fid x tail

#print axioms word
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
