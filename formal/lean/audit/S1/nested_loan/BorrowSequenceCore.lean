import BorrowSequenceWP

/-! The same signature checks as the single-call projection apply to
each function. Parse every command before its unit return in source order. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence
open Windows
set_option maxHeartbeats 4000000

def assemble (p : Schema.Program) (f : Schema.Func) :
    List Schema.Stmt → Regions.Core.Locals → Option Block
  | [],ops => some (.done ops.reverse)
  | (stmt@⟨.Call none _ _ [],_,_⟩)::rest,ops => do
    let plan ← Mixed.atCall p stmt
    guard (plan.loans.all (fun l => !l.exclusive || mutable f l.place.root) &&
      plan.values.all (fun b => copyOK f b.2))
    return .call ops.reverse stmt.site plan (← assemble p f rest [])
  | stmt::rest,ops => do
    let cmd ← Regions.Core.instruction stmt.kind
    guard (localOK p.types f cmd)
    assemble p f rest ((stmt.site,cmd)::ops)

def readFunction (p : Schema.Program) (f : Schema.Func) : Option (Option (Proc × Block)) := do
  if f.intrinsic.isSome then
    guard f.body.isNone
    return none
  let cmd::rev := (← f.body).reverse | none
  let .Return none := cmd.kind | none
  let some signature ← extract p {f with body := some [cmd]} | none
  return some (signature,← assemble p f rev.reverse [])

structure Graph where
  types : Table
  entries : List (Option (Proc × Block))
  entry : Option Nat

def graph (p : Schema.Program) : Option Graph := do
  let items ← p.fns.mapM (readFunction p)
  guard (p.entry.all fun id => (items[id]?.join).isSome)
  return ⟨p.types,items,p.entry⟩

def Graph.env (g : Graph) (rank : Nat → Nat) : Env where
  types := g.types
  lookup i := (g.entries[i]?.join).map Prod.fst
  code i := ((g.entries[i]?.join).map Prod.snd).getD (.done [])
  rank := rank

variable {d : Env} {i : Nat} {f : Proc} {s : Frame}

def Conclusion (d : Env) (i : Nat) (f : Proc) (s : Frame) :=
  let code := ((program d).lookup i).body
  Terminates (program d) code (some s) ∧
    ∃ t, Final d i f s t ∧
      (∃ g, Run (program d) code (some s) (some t) (.ret .unit) g ∧ g) ∧
      (∀ out flow g, Run (program d) code (some s) out flow g →
        g ∧ (flow = .cut ∨ out = some t ∧ flow = .ret .unit)) ∧
      (∀ n > d.rank i, ∀ order, Allowed order → simulate d order n i s = some t) ∧
      ∀ n order u, Allowed order → simulate d order n i s = some u → u = t

theorem conclude (all : AllGoals (program d)) (lookup : d.lookup i = some f)
    (start : Starts d.toWorld f s) : Conclusion d i f s := by
  have pre : ((program d).lookup i).pre (some s) := by rw [link lookup]; exact ⟨_,rfl,start⟩
  have good := Makoto.S1.sound all
  obtain ⟨term,out,v,safe,run,h,post⟩ :=
    good.total i (some s) pre (by rw [link lookup]; rfl)
  rw [link lookup] at post
  obtain ⟨_,t,eq,rfl,rfl,result⟩ := post
  cases eq
  refine ⟨term,t,result,⟨_,run,h⟩,?_,fun _ le _ perm => result.replay lookup perm le,
    fun _ _ _ => result.exact lookup⟩
  intro u flow g reached
  obtain ⟨guarded,cut | ⟨w,rfl,returned⟩⟩ := good.safe i (some s) pre u flow g reached
  · exact ⟨guarded,.inl cut⟩
  rw [link lookup] at returned
  obtain ⟨_,x,initial,rfl,rfl,other⟩ := returned
  cases initial
  exact ⟨guarded,.inr ⟨congrArg some (result.unique lookup other),rfl⟩⟩

def Entire (d : Env) :=
  AllGoals (program d) ∧ Makoto.S1.Correct (program d) ∧
    ∀ i f, d.lookup i = some f → ∀ s, Starts d.toWorld f s → Conclusion d i f s

theorem entire (covered : Covers d) : Entire d :=
  ⟨allGoals covered,Makoto.S1.sound (allGoals covered),
    fun _ _ seen _ => conclude (allGoals covered) seen⟩

theorem reject (lookup : d.lookup i = some f) (start : Starts d.toWorld f s)
    (bad : simulate d plain (d.rank i+1) i s = none) : ¬ AllGoals (program d) := by
  intro all
  obtain ⟨_,_,_,_,_,replayed,_⟩ := conclude all lookup start
  have seen := replayed _ (Nat.lt_succ_self _) plain ordinary
  rw [bad] at seen
  contradiction

def Received (raw : CoreBytes.Bytes) (g : Graph) :=
  ∃ p, CoreBytes.Projected raw Schema.decode p ∧ graph p = some g

theorem fromBytes {raw : CoreBytes.Bytes} {g : Graph} {rank : Nat → Nat}
    (r : Received raw g) (ok : Covers (g.env rank)) :
    (∃ p, CoreBytes.Projected raw Schema.decode p) ∧
      ∀ p, CoreBytes.Projected raw Schema.decode p →
        graph p = some g ∧ Entire (g.env rank) := by
  obtain ⟨p,got,ident⟩ := r
  refine ⟨⟨p,got⟩,?_⟩
  intro q seen
  cases got.unique seen
  exact ⟨ident,entire ok⟩

theorem rejectBytes {raw : CoreBytes.Bytes} {g : Graph} {rank : Nat → Nat}
    (r : Received raw g) (bad : ¬ AllGoals (program (g.env rank))) :
    (∃ p, CoreBytes.Projected raw Schema.decode p) ∧
      ∀ p, CoreBytes.Projected raw Schema.decode p →
        graph p = some g ∧ ¬ Covers (g.env rank) ∧ ¬ AllGoals (program (g.env rank)) := by
  obtain ⟨p,got,ident⟩ := r
  refine ⟨⟨p,got⟩,?_⟩
  intro q seen
  cases got.unique seen
  exact ⟨ident,fun h => bad (allGoals h),bad⟩

end Makoto.S1.Loans.Nested.Borrow.Sequence
