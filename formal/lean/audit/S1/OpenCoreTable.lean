import OpenCoreCoverage

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open Calls (Rank Answer)
open Calls.Mixed (dispatch)

namespace General

/- This checker accepts a natural budget n for structural traversals.
It is deliberately absent from both the machine and the final theorem.
The same generator handles entry, nonrecursive and recursive functions. -/
def main (p : Schema.Program) (r : Rank) (i : Nat) (f : Schema.Func) (n : Nat) :
    Option (List Goal) := do
  guard (Structured.unit f)
  let raw ← f.body
  let last ← raw.getLast?
  guard (Structured.finish last)
  let q ← Calls.Mixed.generate p r i f n raw.dropLast {}
  return q.goals

def item (p : Schema.Program) (r : Rank) (n i : Nat) (f : Schema.Func) : Option (List Goal) :=
  if p.entry == some i then main p r i f n else Calls.Mixed.item p r n i f

def table (p : Schema.Program) (r : Rank) (n : Nat) : Nat → List Schema.Func → Option (List Goal)
  | _, [] => some []
  | i, f :: fs => return (← item p r n i f) ++ (← table p r n (i+1) fs)

def regenerate (p : Schema.Program) (r : Rank) (n : Nat) : Option (List Goal) := do
  let i ← p.entry
  guard (header p ∧ 5 ≤ i ∧ i < p.fns.length)
  table p r n 0 p.fns

def Complete (p : Schema.Program) (r : Rank) (n : Nat) :=
  ∀ i f, p.fns[i]? = some f → ∃ gs, item p r n i f = some gs ∧ Valid gs

variable {p : Schema.Program} {r : Rank} {f : Schema.Func} {i n : Nat} {gs : List Goal}

theorem selected {j : Nat} {fs : List Schema.Func}
    (done : table p r n i fs = some gs) (valid : Valid gs) (pos : fs[j]? = some f) :
    ∃ goals, item p r n (i+j) f = some goals ∧ Valid goals := by
  induction fs generalizing i j gs with
  | nil => contradiction
  | cons g fs ih =>
    simp only [table,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨a,head,b,tail,rfl⟩ := done
    obtain ⟨first,rest⟩ := valid_parts valid
    cases j with
    | zero => cases pos; exact ⟨_,head,first⟩
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact ih tail rest pos

theorem complete (done : regenerate p r n = some gs) (valid : Valid gs) :
    header p = true ∧ Complete p r n ∧
      ∃ i f, p.entry = some i ∧ 5 ≤ i ∧ p.fns[i]? = some f := by
  rw [regenerate] at done
  obtain ⟨i,start,done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨hdr,lower,bound⟩,gen⟩ := guard_ok done
  refine ⟨hdr,?_,i,p.fns[i],start,lower,getElem?_pos p.fns i bound⟩
  intro j g pos
  simpa only [Nat.zero_add] using selected gen valid pos

theorem numeric (all : Complete p r n) (idx : 5 ≤ i) (other : p.entry ≠ some i)
    (pos : p.fns[i]? = some f) :
    ∃ goals, Calls.Mixed.procedure p r i f n = some goals ∧ Valid goals := by
  obtain ⟨goals,atI,proved⟩ := all i f pos
  have miss : ¬ (p.entry == some i) = true := fun e => other (beq_iff_eq.mp e)
  rw [item,if_neg miss,Calls.Mixed.item,if_neg (Nat.not_lt.mpr idx),if_neg miss] at atI
  split at atI
  · exact ⟨goals,atI,proved⟩
  · contradiction

theorem reaches (all : Complete p r n) (h : Nat) :
    ∀ {i : Nat} {f : Schema.Func} {b : Body}, r i < h → 5 ≤ i → p.entry ≠ some i →
      p.fns[i]? = some f → body f = some b → ∀ args, Admitted f b args →
        ∃ t x d, dispatch p n d i args = some (t,x) ∧ Answer f b args t x := by
  induction h with
  | zero => intro i f b small; omega
  | succ h lower =>
    intro i f b bound index nonentry pos read args
    obtain ⟨goals,done,proved⟩ := numeric all index nonentry pos
    have wf := Tuple.wellFounded (fun xs : List Int => Calls.Rec.value (initial xs))
      (Calls.Rec.components f)
    induction args using wf.induction with
    | h args self =>
      intro adm
      have ready : Calls.Mixed.Ready p r i n f (initial args) := by
        intro j g c vs less idx ordinaryFn atFn seen ok
        rcases less with lt | ⟨rfl,smaller⟩
        · exact lower (by omega) idx ordinaryFn atFn seen vs ok
        · cases Option.some.inj (pos.symm.trans atFn)
          cases Option.some.inj (read.symm.trans seen)
          exact self vs smaller ok
      obtain ⟨t,x,d,exec,out⟩ := Calls.Mixed.procedure_sound ready done proved read adm
      refine ⟨t,x,d+1,?_,out⟩
      simp [dispatch,pos,read,guard,Calls.Mixed.eligible_of index nonentry adm,exec,out.1]

#print axioms selected
#print axioms complete
#print axioms numeric
#print axioms reaches
end General
end Makoto.S1.CoreVC.Native.OpenCore
