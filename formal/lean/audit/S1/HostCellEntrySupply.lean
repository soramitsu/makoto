import HostCellEntryRepeat

/-! A transcript produced by the recorder is realizable with any
    remaining tape. This prevents an implication about matching replies
    from holding solely because the caller cannot supply those replies. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Transcript

variable {rs : Machine.Tape obs} {i : Nat} {stock : List Nat}
    {stack : Raw.Spine Raw.Window} {d : HostBox.Change obs}

variable {r : Report obs} {xs ys : Log}

def Allowed (obs : Machine.Obs) (xs : Log) : Prop :=
  ∀ entry ∈ xs, Host.Admitted obs entry.1.call entry.1.initial entry.2

theorem allowed (s : HostBox.Memory obs) (a : Option HostLive.Site) :
    Allowed obs (record s a) := by
  intro e member
  cases a with
  | none => contradiction
  | some site =>
    simp only [record,List.mem_singleton] at member
    subst e
    exact (s.host.tape 0 site).property

theorem admissible (ok : scan p f b o n c s = some r) : Allowed obs r.log := by
  induction n generalizing c s r with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
    obtain ⟨_,_,rest⟩ := ok
    split at rest <;> try contradiction
    · simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at rest
      obtain ⟨_,_,_,_,rfl⟩ := rest
      exact fun _ h => nomatch h
    · simp only [Option.bind_eq_some_iff,Calls.guarded] at rest
      obtain ⟨_,_,res⟩ := rest
      split at res <;> try contradiction
      · simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at res
        obtain ⟨_,_,rfl⟩ := res
        exact allowed s _
      · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at res
        obtain ⟨next,h,rfl⟩ := res
        intro e member
        rcases List.mem_append.mp member with here|later
        · exact allowed s _ e here
        · exact ih h e later

theorem suffix (ok : Allowed obs xs) (tail : Machine.Tape obs) :
    ∃ rs, agrees rs xs ∧ unused rs xs = tail := by
  induction xs with
  | nil => exact ⟨tail,trivial,rfl⟩
  | cons e xs ih =>
    obtain ⟨site,r⟩ := e
    obtain ⟨t,matchTail,last⟩ := ih fun _ member => ok _ (List.mem_cons_of_mem _ member)
    obtain ⟨rs,head,rest⟩ := Machine.extend (a := site) (r := r) (ok _ List.mem_cons_self) t
    exact ⟨rs,⟨head,by rw [rest];exact matchTail⟩,by rw [unused,rest,last]⟩

#print axioms admissible
#print axioms suffix

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
