import HostCellRunFork

/-! A four-state worker contract, independent of its task identifier.
    Fetch-add observes the live counter, including an increment by
    another worker before the current one gets its turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 4800000

abbrev Slot := Option (Tasks.Thread Start Raw.Full.Value)
def mark (n : Nat) : Int := if 2 ≤ n then 1 else 0

def Closing (m : Mutex.Machine) (q : Start) : Prop :=
  ∃ k : EchoCounter.K Start, m.dispatch q = .atomic 2 3 (EchoCounter.op .service k) ∧
    ∀ x : Int, Raw.Data.inRange .U64 x = true → m.dispatch (k 35 (EchoCounter.word x)) = .ret Raw.Full.unit

inductive Phase (m : Mutex.Machine) : Slot → Nat → Prop where
  | initial {q w} (start : m.dispatch q = .next w) (read : Closing m w) :
      Phase m (some (.live 14 q)) 0
  | read {w} (close : Closing m w) : Phase m (some (.live 14 w)) 1
  | reply {v} (ready : m.dispatch v = .ret Raw.Full.unit) : Phase m (some (.live 14 v)) 2
  | done : Phase m (some (.done 14 Raw.Full.unit)) 3

def Lane (m : Mutex.Machine) (active : Bool) (slot : Slot) (n : Nat) : Prop :=
  if active then Phase m slot n else slot = none ∧ n = 0

def Count (r : Table) (x : Int) : Prop :=
  r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩

variable {m : Mutex.Machine} {r u : Table} {tag i j n : Nat}
    {active : Bool} {x : Int} {slot : Slot} {out : Choices.State}

theorem Lane.bound (h : Lane m active slot n) : n ≤ 3 := by
  unfold Lane at h
  split at h
  · cases h <;> decide
  · omega

structure Advances (m : Mutex.Machine) (r u : Table) (active : Bool)
    (i n : Nat) (x : Int) : Prop where
  bound : n < 3
  next : Lane m active (u.tasks.read i) (n+1)
  effect : Count u (x + mark (n+1) - mark n)
  other : ∀ j, j ≠ i → u.tasks.read j = r.tasks.read j
  size : u.tasks.next = r.tasks.next
  cells : ∀ j, j ≠ 2 → u.cells.read j = r.cells.read j
  cursor : u.cells.next = r.cells.next

theorem Lane.move (h : Lane m active (r.tasks.read i) n)
    (wraps : m.wrap 3 = AtomicWords.add) (live : i ≠ Tasks.mainId)
    (count : Count r x) (lo : 0 ≤ x) (hi : x ≤ 2)
    (go : Chosen m r i out) : ∃ u, out = .running u ∧ Advances m r u active i n x := by
  obtain ⟨tag,q,found,fire⟩ := go
  rw [found] at h
  cases active with
  | false => cases (show some (Tasks.Thread.live tag q) = none from h.1)
  | true =>
    change Phase m _ n at h
    cases h with
    | @initial _ w start read =>
      rw [start] at fire
      cases fire
      refine ⟨_,rfl,by decide,?_,?_,?_,rfl,fun _ _ => rfl,rfl⟩
      · simp only [Lane,if_true,Tasks.Pool.resume,Tasks.Table.put]
        exact Phase.read read
      · simpa [mark,Count,Tasks.Pool.resume] using count
      · intro j ne; simp [Tasks.Pool.resume,Tasks.Table.put,ne]
    | read close =>
      obtain ⟨k,act,finish⟩ := close
      rw [act] at fire
      have actual := (EchoCounter.transition wraps count).mp fire
      have valid : Raw.Data.inRange .U64 x = true := by
        change decide (0 ≤ x ∧ x < 2^64) = true
        exact decide_eq_true (by omega)
      refine ⟨_,actual,by decide,?_,?_,?_,rfl,?_,rfl⟩
      · simp only [Lane,if_true,EchoCounter.after,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put]
        exact Phase.reply (finish x valid)
      · have same : EchoCounter.update .service x = x + mark 2 - mark 1 := by
          change (x+1) % (2:Int)^64 = x+1-0
          rw [Int.sub_zero,Int.emod_eq_of_lt (by omega) (by omega)]
        rw [← same]
        exact EchoCounter.contents
      · intro j ne; simp [EchoCounter.after,Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,ne]
      · exact fun _ ne => EchoCounter.other ne
    | reply ready =>
      rw [ready] at fire
      cases fire with
      | exit entry => contradiction
      | finish =>
        refine ⟨_,rfl,by decide,?_,?_,?_,rfl,fun _ _ => rfl,rfl⟩
        · simp only [Lane,if_true,Tasks.Table.put]
          exact Phase.done
        · simpa [mark,Count] using count
        · intro j ne; simp [Tasks.Table.put,ne]

#print axioms Lane.bound
#print axioms Lane.move
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
