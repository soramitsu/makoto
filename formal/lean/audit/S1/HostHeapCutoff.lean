import HostHeapBound

/-! Every initial stock has one name per unit of fuel. Restrict
    observation to the program state, world and allocation cursor.
    The unused suffix of names is bookkeeping for the evaluator. -/
namespace Makoto.S1.HostReserve.VC.Bound
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {obs : Obs} {p : Schema.Program} {f : Func}
  {b : Raw.Budget} {n m : Nat} {cur : Raw.Cursor C} {c : Raw.Config C}
  {s : HostBox.Memory obs} {o : Oracle} {extra : List Nat}

variable {a : Input} {post : Contract} {limit : Bool} {store : Store}

def visiblePost (post : Contract) : Contract :=
  fun p f c z v => post p f c {z with stock := []} v

theorem observed (r : Run Raw.Window obs) :
    accept limit (visiblePost post p f) (enlarge extra r) ↔
      accept limit (visiblePost post p f) r := by
  cases r <;> rfl

def atFuel (a : Input) (n : Nat) := {a with fuel := n}

def base (a : Input) (f : Func) (store : Store) :=
  (visible (Calls.boot f a.fid store a.budget a.input)).foldr Nat.max 0 + 1

theorem stocks (le : n ≤ m) (rs : Machine.Tape obs) :
    attach (boot (atFuel a m) f store) rs =
      grow (attach (boot (atFuel a n) f store) rs)
        (List.range' (base a f store + n) (m-n)) := by
  simp only [atFuel,boot,grow,attach,base,List.range'_append_1,Nat.add_sub_of_le le]

variable {z : Raw.Config Raw.Window}

def runAt (p : Schema.Program) (a : Input) (obs : Obs) (limit : Bool) (post : Contract)
    (f : Func) (z : Raw.Config Raw.Window) (store : Store) (n : Nat) :=
  generate Raw.machine p f obs a.budget limit (visiblePost post p f) n z (boot (atFuel a n) f store)

theorem transport (le : n ≤ m) :
    (runAt p a obs limit post f z store n →
      (limit = false ∨ Raw.rank a.budget z < n) → runAt p a obs limit post f z store m) ∧
    (runAt p a obs limit post f z store m →
      (limit = true ∨ Raw.rank a.budget z < n) → runAt p a obs limit post f z store n) := by
  simp only [runAt,every,fixed]
  have enough (rs : Machine.Tape obs) :
      n ≤ (attach (boot (atFuel a n) f store) rs).stock.length := by simp [attach,boot,atFuel]
  let tail := List.range' (base a f store + n) (m-n)
  constructor
  · intro short bound o rs
    have ok := short o rs
    rw [stocks (a := a) le rs]
    rcases compare (extra := tail) (cur := Raw.machine) (p := p) (f := f) (o := o)
        (b := a.budget) (c := z) (enough rs) le with eq | ⟨low,site,ticks,cut⟩
    · rw [eq]
      exact (observed _).mpr ok
    · rw [cut] at ok
      rcases bound with no | big
      · exact absurd ok.2 (by rw [no]; decide)
      · omega
  · intro long bound o rs
    have ok := long o rs
    rw [stocks (a := a) le rs] at ok
    rcases compare (extra := tail) (cur := Raw.machine) (p := p) (f := f) (o := o)
        (b := a.budget) (c := z) (enough rs) le with eq | ⟨low,site,ticks,cut⟩
    · rw [eq] at ok
      exact (observed _).mp ok
    · rw [cut]
      exact ⟨rfl,bound.resolve_right (by omega)⟩

def threshold (b : Raw.Budget) := 10 * b.steps + 4

theorem initialRank (start : Raw.beginAt Raw.machine p a.fid = some z) :
    Raw.rank a.budget z + 1 = threshold a.budget := by
  simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at start
  obtain ⟨_,_,_,_,rfl⟩ := start
  simp [Raw.rank,Raw.charge,Raw.bill,Raw.cost,Raw.start,threshold]
  <;> omega

theorem enough (proof : conditions p (atFuel a (threshold a.budget)) obs limit (visiblePost post))
    (need : limit = true ∨ threshold a.budget ≤ n) :
    satisfies p (atFuel a n) obs limit (visiblePost post) := by
  obtain ⟨depth,f,z,store,idx,start,prepared,gen⟩ := proof
  apply functionIff.mp
  refine ⟨depth,f,z,store,idx,start,prepared,?_⟩
  have rank := initialRank (p := p) (a := a) start
  rcases Nat.le_total (threshold a.budget) n with more | less
  · exact (transport (a := a) more).1 gen (Or.inr (by omega))
  · exact (transport (a := a) less).2 gen (need.imp_right (by omega))

theorem cutoff :
    conditions p (atFuel a (threshold a.budget)) obs limit (visiblePost post) ↔
    ∀ n, limit = true ∨ threshold a.budget ≤ n →
      satisfies p (atFuel a n) obs limit (visiblePost post) :=
  ⟨fun h _ => enough h,fun h => functionIff.mpr (h _ (Or.inr (Nat.le_refl _)))⟩

#print axioms transport
#print axioms cutoff
end Makoto.S1.HostReserve.VC.Bound
