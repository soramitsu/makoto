import HostMixedShutdownGuardsEffect

/-! A successful host call at the sender's status destination.
    An output buffer would have to come from an explicit mutable
    root in the arguments. Without one only the status can change. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Mutex.Accept
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {Kind : Schema.StmtKind} {args : List Schema.Arg}
    {site : Nat} {sp : Schema.Span} {m u : WorkerTurn.Mem} {a : Raw.Advice}

theorem sent (op : Kind = .Call (some 7) (.Fn 30) args [])
    (free : ∀ i, Schema.Arg.Mut ⟨i,[]⟩ ∉ args)
    (marked : HostLive.Machine.marked p Kind = true)
    (hit : HostLive.Machine.perform p m Kind = .ok ⟨u,a,none⟩) :
    u.calls.live.fid = m.calls.live.fid ∧
    (∀ j, j ≠ 7 → u.calls.live.store.locals[j]? = m.calls.live.store.locals[j]?) ∧
    (∃ z, u.calls.live.store.locals[7]? = some (number z .I64)) ∧
    Raw.plan p a ⟨Kind,site,sp⟩ = .next := by
  simp only [HostLive.Machine.perform,marked,ite_true] at hit
  split at hit <;> try contradiction
  rename_i g call check
  split at hit <;> try contradiction
  rename_i out world done
  cases hit
  have prep := (HostLive.Machine.checked check).2.1
  have ready := HostLive.prepared prep
  have written := (HostLive.safe prep done).store
  obtain ⟨actual,eq,read,_⟩ := ready.arguments
  have empty : call.slot = none := by
    cases slot : call.slot with
    | none => rfl
    | some j =>
      have output := ready.output
      rw [slot] at output
      obtain ⟨arg,member,got⟩ := HostLive.fromActuals read output
      rw [(HostLive.readBuffer got).1] at member
      rw [op] at eq
      injection eq with _ _ same
      subst actual
      exact False.elim (free j member)
  obtain ⟨decl,idx,signature,_⟩ := ready.signature
  have body := (HostSignatures.bodyless signature).2
  have dst : call.dst = 7 := by
    rw [op] at eq
    injection eq with same
    exact Option.some.inj same.symm
  refine ⟨rfl,?_,?_,?_⟩
  · intro j ne
    exact written.other j (by rw [dst];exact ne) (by simp [empty])
  · rw [← dst]
    exact ⟨_,written.status⟩
  rw [eq]
  simp [Raw.plan,Raw.invoke,idx,body]

#print axioms sent
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
