import HostProjectedCalleeLend

/-! A restored loan names the value of its actual final parameter,
    never the entry value by assumption. An interior write forgets the
    caller root. Whole loans recover their full sequence contents. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {views : List Nat} {targets : Calls.Targets} {outs : List (Option Schema.Place × Full.Value)}
    {to : Option Nat}

def Names (args : List Full.Value) (to : Option Nat) (v : Full.Value) :=
  ∀ j, to = some j → Goal.image v = Goal.inputs args j

def set (env : Lengths.Origin) (i : Nat) (to : Option Nat) : Lengths.Origin :=
  fun k => if k = i then to else env k

theorem update (old : Post.Valid args s env) (same : ∀ k, k ≠ i → Calls.Same k s t)
    (new : ∀ j, to = some j → (t.locals[i]?).map Goal.image = some (Goal.inputs args j)) :
    Post.Valid args t (set env i to) := by
  intro k j fact
  unfold set at fact
  split at fact
  · subst k; exact new j fact
  rw [(same k ‹_›).2]
  exact old k j fact

def patchAt (env : Lengths.Origin) (q : Schema.Place) (to : Option Nat) : Lengths.Origin :=
  set env q.localId (if q.proj.isEmpty then to else none)

theorem restored (old : Post.Valid args s env) (names : Names args to v)
    (ok : give s q v = some t) : Post.Valid args t (patchAt env q to) := by
  apply update old (fun _ ne => Calls.giveSame ne ok)
  intro j fact
  obtain ⟨l,pr⟩ := q
  cases pr with
  | nil => exact (given ok).trans (congrArg some (names j fact))
  | cons => contradiction

def restore (up live : Lengths.Origin) : Calls.Targets → Lengths.Origin
  | [] => up
  | (k,place)::rest =>
    let back := match place with
      | none => up
      | some q => patchAt up q (live k)
    restore back (mask live [k]) rest

variable {later after : Store}

theorem returned (up : Post.Valid args s env) (live : Post.Valid args t nextEnv)
    (read : Calls.collect views targets t = some (outs,later))
    (write : Calls.restore ids outs s = some after) : Post.Valid args after (restore env nextEnv targets) := by
  induction targets generalizing s t env nextEnv outs with
  | nil => cases read; cases write; exact up
  | cons target rest ih =>
    obtain ⟨l,place⟩ := target
    simp only [Calls.collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Prod.exists] at read
    obtain ⟨_,_,v,u,take,ys,_,more,rfl,rfl⟩ := read
    have named : Names args (nextEnv l) v := by
      intro j hit
      exact Option.some.inj ((taken take).symm.trans (live l j hit))
    have afterTake : Post.Valid args u (mask nextEnv [l]) :=
      masked live (fun i ne => Calls.takeSame (by simpa using ne) take)
    cases place with
    | none =>
      simp only [Calls.restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at write
      obtain ⟨_,_,tail⟩ := write
      exact ih up afterTake more tail
    | some q =>
      simp only [Calls.restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at write
      obtain ⟨_,_,_,give,tail⟩ := write
      exact ih (restored up named give) afterTake more tail

#print axioms update
#print axioms restored
#print axioms returned
end Makoto.S1.HostReserve.Projected.Callee
