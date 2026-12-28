import HostReserveEngine

/-! The host and allocation interfaces preserve each other's inputs.
    Successful mixed executions account for exactly the identities
    issued by the oracle, across every saved caller. -/
namespace Makoto.S1.HostReserve
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {C : Type} {cur : Raw.Cursor C} {b : Raw.Budget} {n : Nat}
  {obs : Obs} {oracle : Oracle} {p : Schema.Program} {f : Func}
  {s : HostBox.Memory obs} {d : HostBox.Change obs}
  {out : Answer C (HostBox.Memory obs) Raw.Full.Value} {c : Raw.Config C}


private theorem effectOf {stack : Raw.Spine C}
    (ok : effectAt cur (engine obs oracle) p f s stack = .ok d) :
    effectAt cur (HostBox.engine obs oracle) p f s stack = .ok d ∨
      BoxOracle.Flow oracle (box s) (box d.data) ∧ s.stock.length ≤ d.data.stock.length + 1 := by
  match stack with
  | [] => exact .inl ok
  | .loop _ phase _ :: _ => cases phase <;> exact .inl ok
  | .block x :: _ =>
    rw [effectAt] at ok ⊢
    cases found : cur.fetch x with
    | none => rw [found] at ok; exact .inl ok
    | some pair =>
      obtain ⟨stmt,rest⟩ := pair
      rw [found] at ok
      change perform oracle p s stmt.kind = .ok d at ok
      rcases casesOf ok with plain | ⟨a,id,ids,_,stock,rfl⟩
      · exact .inl plain
      · exact .inr (flow a oracle stock)

theorem effectFlow {stack : Raw.Spine C}
    (ok : effectAt cur (engine obs oracle) p f s stack = .ok d) :
    BoxOracle.Flow oracle (box s) (box d.data) := by
  rcases effectOf ok with plain | reserve
  · exact HostBox.effectFlow plain
  · exact reserve.1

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


theorem books (oracle : Oracle) (s : HostBox.Memory obs) :
    (engine obs oracle).books s = Calls.engine.books s.host.calls ++ s.stock :=
  HostBox.books oracle s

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


theorem budget {z : Raw.Config C} {u : HostBox.Memory obs}
    (path : Live cur (engine obs oracle) p f b n c s z u) :
    s.stock.length ≤ u.stock.length + n := by
  induction path with
  | here => exact Nat.le_refl _
  | more go _ ih =>
    rcases effectOf go.1 with plain | reserve
    · have prev : Go cur (HostBox.engine obs oracle) p f b _ _ _ := ⟨plain,go.2⟩
      have used := HostBox.budget (Live.more prev (.here _ _))
      omega
    · have used := reserve.2
      omega

variable {a : HostBox.Request obs} {bytes : List UInt8} {u : HostBox.Memory obs}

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

theorem remaining {c z : Raw.Config Raw.Window} {n : Nat} {store : Store}
    (path : Live Raw.machine (engine obs a.oracle) p f a.budget n c (start a f store) z u)
    (fuel : n < a.fuel) : 0 < u.stock.length := by
  have used := budget path
  simp only [HostBox.start,HostBox.initial,List.length_range'] at used
  omega

/-- Shared arguments are part of the fresh-name exclusion set. Only
    the exclusive inventory of the input contributes to conservation. -/
theorem fromBytes {out : Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value}
    (ok : entry bytes a = .success out) :
    ∃ p f c store, Raw.decodeAll bytes = some p ∧ p.fns[a.fid]? = some f ∧
      Raw.beginAt Raw.machine p a.fid = some c ∧ Calls.prepare p f a.args = some store ∧
      Raw.Full.Correct Raw.machine (engine obs a.oracle) p f a.budget c (start a f store) out ∧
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
  obtain ⟨le,nodup,issued,stock,grants,perm⟩ := owners unique ok
  refine ⟨p,f,c,store,read,idx,first,init,correct unique ok,le,nodup,issued,stock,grants,?_⟩
  rw [← opening.1]
  exact perm

#print axioms driveFlow
#print axioms correct
#print axioms owners
#print axioms budget
#print axioms remaining
#print axioms fromBytes
end Makoto.S1.HostReserve
