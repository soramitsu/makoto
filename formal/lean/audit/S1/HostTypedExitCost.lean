import HostTypedExitBound
import TaskSelectionRange

/-! A sufficient bound for the suffix needs allowances only for
    live workers at reachable states, with no global frame invariant.
    The entry may have zero allowance. Joining, allocating, taking a
    lock and creating a new worker all use the ordinary firing rules. -/
namespace Makoto.S1.Tasks.Shutdown
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {r u v : Pool Q V} {n k : Nat} {x : V} {f : F} {out : State Q V F}

variable {pay : Q → Nat}

def Funded (m : Machine Q V F) (pay : Q → Nat) (r : Pool Q V) :=
  ∀ a, Reachable m (.running r) (.running a) →
    ∀ i tag q, i ≠ mainId → a.tasks.read i = some (.live tag q) →
      0 < pay q ∧ Bound.spends m pay q (m.dispatch q)

def sum (pay : Q → Nat) (r : Pool Q V) := Bound.total pay r.tasks r.tasks.next

theorem consumes {tag : Tag} {entry : Q}
    (fromStart : Reachable m (initial tag entry) (.running r))
    (paid : Funded m pay r) (path : Delay m n r u) : n + sum pay u ≤ sum pay r := by
  induction path with
  | nil => simp
  | @cons n a b c one rest ih =>
    have move := stepOf one
    have go : Reachable m (.running a) (.running b) := .step .refl move
    have more : Funded m pay b := fun t seq => paid t (extend go seq)
    have later := ih (.step fromStart move) more
    obtain ⟨i,t,q,away,live,fire⟩ := one
    have valid : a.tasks.Valid (fun _ _ => True) := Selection.Terminal.Search.bounded fromStart
    obtain ⟨pos,less⟩ := paid _ .refl i t q away live
    have use : sum pay b < sum pay a :=
      Bound.fire live (valid.2 _ _ live).1.2 pos less fire
    omega

theorem deadline {tag : Tag} {entry : Q}
    (fromStart : Reachable m (initial tag entry) (.running r))
    (stable : Stable m r x) (paid : Funded m pay r) :
    Ends m r x (sum pay r + 1) := by
  apply (exactBound stable).mpr
  rintro ⟨_,path⟩
  have bound := consumes fromStart paid path
  omega

theorem exactAt {tag : Tag} {entry : Q}
    (fromStart : Reachable m (initial tag entry) (.running r))
    (stable : Stable m r x) (paid : Funded m pay r)
    (full : Delay m (sum pay r) r u) :
    Ends m r x (sum pay r + 1) ∧ ∀ k, Ends m r x k → sum pay r < k :=
  (least stable).mpr ⟨⟨u,full⟩,(exactBound stable).mp (deadline fromStart stable paid)⟩

#print axioms consumes
#print axioms deadline
#print axioms exactAt
end Makoto.S1.Tasks.Shutdown
