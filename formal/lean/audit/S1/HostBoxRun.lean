import HostBoxEngine

/-! The host and allocation interfaces preserve each other's inputs.
    Successful mixed executions account for exactly the identities
    issued by the oracle, across every saved caller. -/
namespace Makoto.S1.HostBox
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {C : Type} {cur : Raw.Cursor C} {b : Raw.Budget} {n : Nat}
  {obs : Obs} {oracle : Oracle} {p : Schema.Program} {f : Func}
  {s : Memory obs} {d : Change obs} {k : StmtKind} {l i : Nat} {o : Schema.Operand}
  {out : Answer C (Memory obs) Raw.Full.Value} {c : Raw.Config C}

private theorem tag {ty : Schema.Ty} (ok : BoxOracle.inputType p f i = some ty) :
    marked p (.Call (some l) (.Fn i) [.Value o] []) = true := by
  simp only [BoxOracle.inputType,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,idx,ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
  have op : Calls.opOf g = some .BoxTryNew := ok.choose_spec.1.1
  simp only [marked,idx,Option.bind_some]
  unfold Calls.opOf at op
  split at op <;> try contradiction
  cases op
  simp_all

/-- The original typed local rule is sufficient for allocation inside
    any activation, with the same shared-view guard as Calls.perform. -/
theorem checked {st z : Static.St} {a : Nat} {as : List Nat}
    (active : p.fns[s.host.calls.live.fid]? = some f)
    (models : Static.Models p f st s.host.calls.live.store)
    (stock : s.stock = a::as) (ok : BoxOracle.check p f st l i o = some z)
    (quiet : clear s.host.calls (.Call (some l) (.Fn i) [.Value o] []) = true)
    (oracle : Oracle) :
    ∃ t, perform oracle p s (.Call (some l) (.Fn i) [.Value o] []) = .ok {data := commit s t} ∧
      Static.Models p f z t.store ∧ BoxOracle.Response oracle (box s) l o t := by
  obtain ⟨t,ran,typed,answer⟩ := BoxOracle.checked (s := box s) models stock ok oracle
  simp only [BoxOracle.check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ty,decl,_⟩ := ok
  simp only [BoxOracle.perform,BoxOracle.select,bindOk,reqOk,mustOk,pureOk] at ran
  obtain ⟨_,_,_,put,eq⟩ := ran
  cases eq
  refine ⟨t,?_,typed,answer⟩
  rw [perform,if_pos (tag decl)]
  simp [allocate,active,BoxOracle.select,quiet,decl,put,guard]

/-- The host rule runs in the current frame and never advances the
    allocation oracle. The next host choice comes from the tail. -/
theorem host {a : HostLive.Site} {t : Store} {u : Effects.World}
    (ok : Machine.check p s.host.calls k = some (f,a))
    (done : HostLive.step p f k obs s.host.calls.live.store s.host.world (s.host.tape 0 a).val =
      some (t,u)) (oracle : Oracle) :
    perform oracle p s k = .ok {data := {s with
      host := ⟨Machine.put s.host.calls t,u,Machine.tail s.host.tape⟩}} := by
  have skip : marked p k = false := by
    obtain ⟨_,args,rfl,_⟩ := Machine.called ok
    obtain ⟨decl,idx,valid,_⟩ := (HostLive.prepared (Machine.checked ok).2.1).signature
    simp [marked,idx,(HostSignatures.bodyless valid).1]
  rw [perform,if_neg (by simp [skip])]
  have ran : Machine.perform p s.host k = _ := Machine.host ok done
  rw [ran]
  rfl

private theorem other {e : X (Machine.Change obs)} (ok : ordinary s e = .ok d) :
    BoxOracle.Flow oracle (box s) (box d.data) := by
  cases e with
  | error => contradiction
  | ok a => cases ok; exact ⟨Nat.le_refl _,[],rfl,by simp [box]⟩

theorem performFlow (ok : perform oracle p s k = .ok d) : BoxOracle.Flow oracle (box s) (box d.data) := by
  unfold perform at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i t got
    cases ok
    obtain ⟨_,_,_,_,_,ran⟩ := allocated got
    exact BoxOracle.installFlow ran
  · exact other ok

theorem effectFlow {stack : Raw.Spine C}
    (ok : effectAt cur (engine obs oracle) p f s stack = .ok d) :
    BoxOracle.Flow oracle (box s) (box d.data) := by
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact performFlow ok
    · cases ok; exact .refl _ _
  · exact other ok
  · cases ok; exact .refl _ _

theorem driveFlow (ok : drive cur (engine obs oracle) p f b n c s = .success out) :
    BoxOracle.Flow oracle (box s) (box out.memory) := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effectOk
    have here := effectFlow effectOk
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · cases rest : drive cur (engine obs oracle) p f b n (Raw.step cur p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q => rw [rest] at ok; cases ok; exact here.trans (ih (out := q) rest)
    · split at ok <;> try contradiction
      cases ok
      exact here

/-- Shared views contribute no ownership, but their visible names still
    constrain freshness, including a loan from outside the program. -/
def visible (s : Calls.State) : List Nat := s.acts.flatMap fun a => a.store.inventory

theorem recorded {m : Calls.State} {a : Nat} (h : a ∈ Calls.engine.books m) :
    a ∈ visible m := by
  simp only [Engine.books,Calls.engine,List.mem_append,List.mem_flatMap] at h
  apply List.mem_flatMap.mpr
  rcases h with ⟨x,at',gone⟩ | ⟨x,at',owned⟩
  · exact ⟨x,at',List.mem_append.mpr (.inl gone)⟩
  · exact ⟨x,at',List.mem_append.mpr (.inr (Calls.seenSub.subset owned))⟩

def initial (m : Machine.Memory obs) (next count : Nat) : Memory obs :=
  ⟨m,next,List.range' ((visible m.calls).foldr Nat.max 0 + 1) count⟩

theorem above {m : Machine.Memory obs} {next count a b : Nat}
    (old : a ∈ visible m.calls) (new : b ∈ (initial m next count).stock) : a < b := by
  have bound := BoxOracle.upper old
  obtain ⟨i,_,rfl⟩ := List.mem_range'.mp new
  omega

theorem fresh {m : Machine.Memory obs} (unique : (Calls.engine.books m.calls).Nodup)
    (oracle : Oracle) (next count : Nat) :
    ((engine obs oracle).books (initial m next count)).Nodup := by
  rw [books]
  refine List.nodup_append.mpr ⟨unique,List.nodup_range',fun a present b stock eq => ?_⟩
  change a ∈ Calls.engine.books m.calls at present
  exact (Nat.ne_of_lt (above (recorded present) stock)) eq

theorem correct (distinct : ((engine obs oracle).books s).Nodup)
    (ok : drive cur (engine obs oracle) p f b n c s = .success out) :
    Raw.Full.Correct cur (engine obs oracle) p f b c s out :=
  Raw.Full.correct (lawful obs oracle) distinct ok

/-- Cancel the unused fresh stock. Count identities held in the result,
    still present in the ordinary stack, and retired, without double
    counting shared slots or counting reserved names as grants. -/
theorem owners (distinct : ((engine obs oracle).books s).Nodup)
    (ok : drive cur (engine obs oracle) p f b n c s = .success out) :
    s.next ≤ out.memory.next ∧
    (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
    ∃ issued, s.stock = issued ++ out.memory.stock ∧
      BoxOracle.grants oracle out.memory.next = BoxOracle.grants oracle s.next + issued.length ∧
      (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
        (Calls.engine.books s.host.calls ++ issued) := by
  obtain ⟨le,issued,stock,count⟩ := driveFlow ok
  obtain ⟨_,_,_,⟨_,_,perm,nodup,_⟩,_⟩ := correct distinct ok
  change s.stock = issued ++ out.memory.stock at stock
  rw [books,books,stock,← List.append_assoc,← List.append_assoc] at perm
  rw [books,← List.append_assoc] at nodup
  refine ⟨le,(List.nodup_append.mp nodup).1,issued,stock,count,?_⟩
  apply List.perm_iff_count.mpr
  intro i
  have eq := List.perm_iff_count.mp perm i
  rw [List.count_append,List.count_append (l₁ := Calls.engine.books s.host.calls ++ issued)] at eq
  exact Nat.add_right_cancel eq

#print axioms checked
#print axioms host
#print axioms driveFlow
#print axioms correct
#print axioms owners
end Makoto.S1.HostBox
