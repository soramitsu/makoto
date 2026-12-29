import SharedHeapCounts

/-! External reference packets alongside a real Calls.State. Each
    activation has one packet. The ordinary owner inventory and the
    external table must be disjoint on entry. The partition of the
    packets is furnished by the caller-specific argument/return rule. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Frames
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Stack where
  calls : Calls.State
  live : List Nat
  saved : List (List Nat)

def Stack.refs (q : Stack) := q.live ++ q.saved.flatten
def Stack.books (q : Stack) (s : State) := Calls.engine.books q.calls ++ s.books

structure Linked (q : Stack) (s : State) : Prop where
  good : Good s
  length : q.saved.length = q.calls.saved.length
  distinct : (q.books s).Nodup

variable {p : Schema.Program} {q : Stack} {s t : State}
    {d : Calls.Change} {child parent restored : List Nat}

private theorem account {out : Stack} (prior : Linked q s)
    (kept : Full.Kept Calls.engine q.calls d) (none : d.result = none)
    (refStep : Balance s t q.refs out.refs) (ran : out.calls = d.data)
    (stack : out.saved.length = d.data.saved.length) :
    Linked out t ∧ (out.books t).Perm (q.books s) := by
  have paid : (out.books t).Perm (q.books s) := by
    rw [List.perm_iff_count]
    intro id
    have stable := kept.1 id
    simp only [none,emitted,List.count_nil,Nat.add_zero] at stable
    simp only [Stack.books,ran,List.count_append,stable,refStep.kept.2.count_eq]
  exact ⟨⟨refStep.kept.1,ran.symm ▸ stack,paid.nodup_iff.mpr prior.distinct⟩,paid⟩

theorem pushed {dst : Option Nat} {id : Nat} {args : List Arg} {ghosts : List Spec}
    (prior : Linked q s)
    (clear : ∀ l ∈ q.calls.live.views, l ∉ args.flatMap Calls.claimed)
    (ran : Calls.call p q.calls dst id args ghosts = .ok d)
    (handoff : Balance s t q.live (child ++ parent)) :
    let out : Stack := ⟨d.data,child,parent::q.saved⟩
    Balance s t q.refs out.refs ∧ Linked out t ∧ (out.books t).Perm (q.books s) ∧
    ∃ store, d.data.saved = {q.calls.live with store}::q.calls.saved := by
  have core := (Calls.callKept clear ran).1
  have lift : Balance s t q.refs (child ++ (parent::q.saved).flatten) := by
    simpa only [Stack.refs,List.flatten_cons,List.append_assoc] using handoff.frame q.saved.flatten
  simp only [Calls.call,bindOk,reqOk,mustOk,pureOk,Prod.exists] at ran
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ran
  refine ⟨lift,?_⟩
  obtain ⟨ok,paid⟩ := account (out := ⟨_,child,parent::q.saved⟩) prior core rfl lift rfl
    (by simp [prior.length])
  exact ⟨ok,paid,_,rfl⟩

theorem resumed {up : Calls.Act} {outer : List Calls.Act} {older : List (List Nat)}
    {arg : Option Schema.Operand}
    (prior : Linked q s) (core : q.calls.saved = up::outer)
    (packets : q.saved = parent::older)
    (ran : Calls.perform p q.calls (.Return arg) = .ok d)
    (handoff : Balance s t (q.live ++ parent) restored) :
    let out : Stack := ⟨d.data,restored,older⟩
    Balance s t q.refs out.refs ∧ Linked out t ∧ (out.books t).Perm (q.books s) ∧
    d.data.saved = outer ∧ ∃ store, d.data.live = {up with store} := by
  have preserved := (Calls.performed ran).1
  have lift : Balance s t q.refs (restored ++ older.flatten) := by
    simpa only [Stack.refs,packets,List.flatten_cons,List.append_assoc] using handoff.frame older.flatten
  have length := prior.length
  rw [core,packets,List.length_cons,List.length_cons] at length
  cases arg <;> simp only [Calls.perform,bindOk,mustOk,reqOk,Prod.exists,Calls.answer,core,pureOk] at ran
  all_goals obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ran
  all_goals
    refine ⟨lift,?_⟩
    obtain ⟨ok,paid⟩ := account (out := ⟨_,restored,older⟩) prior preserved rfl lift rfl
      (Nat.succ.inj length)
    exact ⟨ok,paid,rfl,_,rfl⟩

end Makoto.S1.Raw.Full.SharedHeap.Frames
