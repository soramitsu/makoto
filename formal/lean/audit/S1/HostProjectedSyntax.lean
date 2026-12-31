import HostProjectedCheck

/-! The dynamic decoder uses the caller declaration for the type.
    Runtime paths must also resolve on the actual store, checking
    bounds tickets and payload tags. No static-state lookup is used. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

def readPlan (p : Schema.Program) (f : Func) : StmtKind → Option Plan
  | .Call (some l) (.Fn j) [.Mut v,.Value arg] [] => do
    let g ← p.fns[j]?
    let root ← f.locals[v.localId]?
    let .Vec ty ← Static.follow p (fun _ _ _ => true) [] root.ty v.proj | none
    let w ← stride ty
    let r : Plan := ⟨l,j,v,arg,ty,w⟩
    guard (signature p f g ty ∧ mutableRoot f v.localId ∧ destination f l ∧
      Calls.gentle f r.call ∧ v.localId ≠ l ∧ Static.mentions l v.proj = false)
    return r
  | _ => none

theorem follow {pre proj : List Schema.Proj} {a b : Schema.Ty}
    {ok : List Schema.Proj → Schema.Proj → Option Nat → Bool}
    (typed : Static.follow p ok pre a proj = some b) :
    Static.follow p (fun _ _ _ => true) pre a proj = some b := by
  fun_induction Static.follow p ok pre a proj
  case case1 => exact typed
  case case3 ih =>
    rename_i eq
    simpa [Static.follow,eq] using ih typed
  case case4 | case7 => contradiction
  all_goals
    rename_i ih
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at typed
  case case2 =>
    obtain ⟨_,one,_,two,rest⟩ := typed
    simp [Static.follow,one,two,ih _ rest]
  case case5 =>
    obtain ⟨⟨_,_⟩,one,_,_,rest⟩ := typed
    simp [Static.follow,one,guard,ih _ rest]
  case case6 =>
    obtain ⟨_,_,_,one,_,two,rest⟩ := typed
    simp [Static.follow,one,two,guard,ih _ rest]

variable {r : Plan}

theorem Rule.readPlan (rule : Rule p f st k r u) :
    Projected.readPlan p f k = some r := by
  have ty := rule.place
  simp only [Static.place,Option.bind_eq_bind,Option.bind_eq_some_iff] at ty
  obtain ⟨decl,root,types⟩ := ty
  obtain ⟨g,fn,sig⟩ := rule.record
  simp only [rule.syntaxAt,Plan.call,Projected.readPlan,fn,root,follow types,rule.width,
    Option.bind_eq_bind,Option.bind_some]
  change (do
     guard (signature p f g r.elem ∧ mutableRoot f r.target.localId ∧ destination f r.dst ∧
       Calls.gentle f r.call ∧ r.target.localId ≠ r.dst ∧ Static.mentions r.dst r.target.proj = false)
     return r) = some r
  simp [sig,rule.mutable,rule.output,rule.quiet,rule.distinct,rule.independent,guard]

theorem parsed (ok : readPlan p f k = some r) : k = r.call ∧ r.target.localId ≠ r.dst := by
  unfold readPlan at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,ok⟩ := ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,⟨_,_,_,_,ne,_⟩,rfl⟩ := ok
  exact ⟨rfl,ne⟩

#print axioms follow
#print axioms Rule.readPlan
#print axioms parsed
end Makoto.S1.HostReserve.Projected
