import HostHeapHandoffControl

/-! A handoff takes one live Shared argument by move. A recipient
    must have a checked unit return and no further ordinary calls.
    Multiple such calls can occur sequentially in the original arm.
    The computed cost includes each call and the recipient's return. -/
namespace Makoto.S1.HostReserve.Shared.Handoff
open Schema Raw Full Raw.Full.SharedHeap Alias
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


def work (p : Schema.Program) (g : Func) (a : Interface) : Option Nat := do
  guard (g.ret = .Unit ∧ g.intrinsic = none ∧ g.effects = [] ∧
    g.requires = [] ∧ g.ensures = [])
  guard ((match g.params with | [⟨0,.Value⟩] => true | _ => false : Bool) = true)
  guard (slotKinds 1 g.locals && typedAt g 0 (.Shared a.ty))
  let code ← g.body
  let ⟨.Return none,_,_⟩::tail := code.reverse | none
  guard (scan p g a [0] tail.reverse)
  return code.length

def send (p : Schema.Program) (f : Func) (a : Interface)
    (slots : List Nat) (i j : Nat) : Option Nat := do
  guard (j ∈ slots ∧ typedAt f j (.Shared a.ty) = true)
  let g ← p.fns[i]?
  work p g a

def cost (p : Schema.Program) (f : Func) (a : Interface) : List Nat → Block → Option Nat
  | slots,[] => if slots.isEmpty then some 0 else none
  | slots,stmt::tail => do
    match user stmt.kind with
    | some (i,j) =>
      let body ← send p f a slots i j
      let more ← cost p f a (slots.erase j) tail
      return 1+body+more
    | none =>
      let ns ← nextSlots p f a slots stmt.kind
      let more ← cost p f a ns tail
      return 1+more

variable {p : Schema.Program} {f g : Func} {a : Interface} {i j n : Nat} {slots : List Nat}

theorem recipient (ok : send p f a slots i j = some n) :
    j ∈ slots ∧ typedAt f j (.Shared a.ty) = true ∧
    ∃ g code site loc, p.fns[i]? = some g ∧ g.ret = .Unit ∧
      g.params = [⟨0,.Value⟩] ∧ typedAt g 0 (.Shared a.ty) = true ∧
      0 < g.locals.length ∧ g.body = some (code ++ [⟨.Return none,site,loc⟩]) ∧
      scan p g a [0] code = true ∧ n = code.length+1 := by
  simp only [send,work,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Bool.and_eq_true] at ok
  obtain ⟨_,⟨on,ty⟩,g,fn,_,⟨ret,_⟩,_,params,_,⟨_,first⟩,body,defn,last⟩ := ok
  split at last <;> try contradiction
  rename_i site loc back rev
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.some.injEq] at last
  obtain ⟨_,checked,rfl⟩ := last
  have eq : body = back.reverse ++ [⟨.Return none,site,loc⟩] := by
    rw [← List.reverse_reverse body,rev,List.reverse_cons]
  refine ⟨on,ty,g,back.reverse,site,loc,fn,ret,?_,first,?_,by rw [defn,eq],checked,?_⟩
  · split at params <;> first | contradiction | assumption
  · simp only [typedAt,Option.any_eq_true] at first
    obtain ⟨_,idx,_⟩ := first
    exact (List.getElem?_eq_some_iff.mp idx).choose
  · simp [eq]

theorem direct {op : StmtKind} (pick : user op = some (i,j)) : op = pass i j := by
  unfold user at pick
  split at pick <;> try contradiction
  cases pick
  rfl

#print axioms recipient
#print axioms direct
end Makoto.S1.HostReserve.Shared.Handoff
