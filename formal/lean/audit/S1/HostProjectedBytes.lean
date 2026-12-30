import HostProjectedReached

/-! Decode the original bytes and use the ordinary prepared memory.
    Successful executions keep exactly the input ownership inventory
    plus the fresh identities the allocation oracle actually granted. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open HostBox
variable {obs : Machine.Obs} {oracle : Heap.Oracle} {c : Config Window}
    {m : HostBox.Memory obs} {out : Answer Window (HostBox.Memory obs) Full.Value}
    {n : Nat} {b : Budget} {bytes : List UInt8} {a : HostBox.Request obs}

def enter (p : Schema.Program) (a : HostBox.Request obs) : HostBox.Result obs :=
    if a.budget.depth = 0 then .rejected .limit 0 0 else
    match p.fns[a.fid]?,Raw.beginAt Raw.machine p a.fid with
    | some f,some c =>
      match Calls.prepare p f a.args with
      | some store => drive Raw.machine (engine obs a.oracle) p f a.budget a.fuel c (start a f store)
      | none => .rejected .invalid 0 0
    | _,_ => .rejected .invalid 0 0

def entry (bytes : List UInt8) (a : HostBox.Request obs) : HostBox.Result obs :=
  match Raw.decodeAll bytes with
  | some p => enter p a
  | none => .rejected .invalid 0 0

theorem earlier (ok : HostReserve.entry bytes a = .success out) :
    entry bytes a = .success out := by
  unfold HostReserve.entry at ok
  unfold entry
  split at ok <;> try contradiction
  rename_i p read
  unfold HostReserve.enter at ok
  split at ok <;> try contradiction
  rename_i deep
  split at ok <;> try contradiction
  rename_i f c idx first
  split at ok <;> try contradiction
  rename_i store init
  simp only [read,enter,deep,if_false,idx,first,init]
  exact extendsDrive ok

theorem through (ok : drive machine (engine obs oracle) p f b n c m = .success out) :
    BoxOracle.Flow oracle (box m) (box out.memory) := by
  induction n generalizing c m out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effect
    have here : BoxOracle.Flow oracle (box m) (box d.data) := by
      rcases classified effect with old|projected
      · exact HostReserve.effectFlow old
      exact projected.1
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · cases rest : drive machine (engine obs oracle) p f b n
          (Raw.step machine p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success y =>
        rw [rest] at ok
        cases ok
        exact here.trans (ih (out := y) rest)
    split at ok <;> try contradiction
    cases ok
    exact here

theorem fromBytes (ok : entry bytes a = .success out) :
    ∃ p f c store, Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some f ∧
      Raw.beginAt machine p a.fid = some c ∧ Calls.prepare p f a.args = some store ∧
      Full.Correct machine (engine obs a.oracle) p f a.budget c (start a f store) out ∧
      a.next ≤ out.memory.next ∧ (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
      ∃ issued, (start a f store).stock = issued ++ out.memory.stock ∧
        BoxOracle.grants a.oracle out.memory.next = BoxOracle.grants a.oracle a.next + issued.length ∧
        (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf f) 0 a.args ++ issued) := by
  unfold entry at ok
  split at ok <;> try contradiction
  rename_i p read
  unfold enter at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i f c idx first
  split at ok <;> try contradiction
  rename_i store init
  have opening := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) init
  have unique : ((engine obs a.oracle).books (start a f store)).Nodup :=
    HostBox.fresh (by rw [opening.1]; exact opening.2) a.oracle a.next a.fuel
  have correct := Full.correct (lawful obs a.oracle) unique ok
  obtain ⟨le,issued,stock,grants⟩ := through ok
  have final := correct.2.2.2.1
  obtain ⟨_,_,perm,nodup,_⟩ := final
  have books (z : HostBox.Memory obs) :
      (engine obs a.oracle).books z = Calls.engine.books z.host.calls ++ z.stock :=
    HostBox.books a.oracle z
  change (start a f store).stock = issued ++ out.memory.stock at stock
  rw [books,books,stock,← List.append_assoc,← List.append_assoc] at perm
  rw [books,← List.append_assoc] at nodup
  refine ⟨p,f,c,store,read,idx,first,init,correct,le,(List.nodup_append.mp nodup).1,
    issued,stock,grants,?_⟩
  rw [← opening.1]
  apply List.perm_iff_count.mpr
  intro i
  have eq := perm.count_eq i
  rw [List.count_append,List.count_append (l₁ := Calls.engine.books
    (start a f store).host.calls ++ issued)] at eq
  exact Nat.add_right_cancel eq

#print axioms earlier
#print axioms through
#print axioms fromBytes
end Makoto.S1.HostReserve.Projected
