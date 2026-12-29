import HostHeapDelegatedSite

/-! Retain the same budget and contract obligations as an ordinary
    package entry. At depth one a handoff entry reports a limit. At
    depth two its computed count suffices for either oracle answer. -/
namespace Makoto.S1.HostReserve.Shared.Delegated
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


open StaticBox.Across

def wrapped (f : Func) (a : Interface) (count : Nat) (p : Schema.Program) (q : VC.Input)
    (limit : Bool) (post : VC.Contract) : Prop :=
  ∀ fuel o, let v := VC.Bound.atFuel q fuel
    Handoff.Safe p f a count v o ∧
    match Handoff.enter p a v o with
    | .rejected why .. => why = .limit ∧ (limit = true ∨ fuel < Handoff.frames count (o q.next))
    | .success out => post p f out.state (visible q f out.memory.mem) out.value

def test (interfaces : List Interface) : VC.Package.TestEntry :=
  fun p q obs limit post =>
    match p.fns[q.fid]?.bind (choose interfaces p) with
    | some (a,_,count) => ∃ f, p.fns[q.fid]? = some f ∧ wrapped f a count p q limit post
    | none => Alias.test interfaces p q obs limit post

def standalone (interfaces : List Interface) (p : Schema.Program) (n : Nat) (f : Func) :=
  match choose interfaces p f,Alias.pick interfaces p f,Shared.lookup interfaces p f with
  | some _,_,_ | none,some _,_ | none,none,some _ => f.ensures.isEmpty
  | none,none,none => f.ensures.all (sameLength f) && (StaticBox.Across.measure p f n).isSome

def Entry [Raw.Full.Goal.Meaning] (interfaces : List Interface) (p : Schema.Program)
    (next i : Nat) (f : Func) : Prop :=
  ∀ args, Static.Admissible p f args → Raw.Full.Goal.Requires p f args → ∀ input,
    (∀ b : Budget, 0 < b.depth → ∀ obs world,
      test interfaces p ⟨i,args,b,0,next,world,input⟩ obs true (VC.Package.promises args)) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Budget,
      0 < b.depth → depth ≤ b.depth → steps ≤ b.steps → ∀ obs world,
      test interfaces p ⟨i,args,b,0,next,world,input⟩ obs false (VC.Package.promises args))

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {f : Func} {a : Interface}
    {r : Alias.Body} {q : VC.Input} {n i count : Nat} {interfaces : List Interface}
    {limit : Bool} {bytes : List UInt8} {code : Block}

theorem handoff (ok : Handoff.check p f a = some (r,count))
    (idx : p.fns[q.fid]? = some f) (good : Static.Admissible p f q.args) (claims : f.ensures = [])
    (large : limit = false → 2 ≤ q.budget.depth ∧ Handoff.ticks count true ≤ q.budget.steps) :
    wrapped f a count p q limit (VC.Package.promises q.args) := by
  intro fuel o
  have safe := Handoff.verified (q := VC.Bound.atFuel q fuel) ok idx good o
  refine ⟨safe,?_⟩
  cases run : Handoff.enter p a (VC.Bound.atFuel q fuel) o with
  | success out =>
    intro c mem
    simp [claims] at mem
  | rejected why site time =>
    obtain ⟨_,_,_,_,_,result⟩ := safe
    rw [run] at result
    refine ⟨result.1,?_⟩
    cases limit with
    | true => exact .inl rfl
    | false =>
      obtain ⟨depth,room⟩ := large rfl
      have bound : Handoff.ticks count (o q.next) ≤ Handoff.ticks count true := by
        cases o q.next <;> simp [Handoff.ticks,Handoff.charged]
      rcases result.2 with h|h|h
      · exact (Nat.not_le.mpr h depth).elim
      · exact (Nat.not_le.mpr h (Nat.le_trans bound room)).elim
      · exact .inr h

theorem individual (read : Raw.decodeAll bytes = some p) (decl : Bridge.declarations p = true)
    (hosts : GateRaw.Drive.bodyless p = true) (idx : p.fns[i]? = some f)
    (fn : f.body = some code) (rule : standalone interfaces p n f = true) (next : Nat) :
    Entry interfaces p next i f := by
  intro args good _ input
  unfold standalone at rule
  simp only [test,idx,Option.bind_some]
  cases pick : choose interfaces p f with
  | some pair =>
    obtain ⟨a,r,c⟩ := pair
    rw [pick] at rule
    have claims : f.ensures = [] := List.isEmpty_iff.mp rule
    have checked := chosen pick
    constructor
    · intro b pos obs world
      exact ⟨f,rfl,handoff checked idx good claims (by intro h; contradiction)⟩
    · intro _
      exact ⟨2,Handoff.ticks c true,fun _ _ d t _ _ =>
        ⟨f,rfl,handoff checked idx good claims (fun _ => ⟨d,t⟩)⟩⟩
  | none =>
    rw [pick] at rule
    simp only [Alias.test,idx,Option.bind_some]
    cases found : Alias.pick interfaces p f with
    | some pair =>
      obtain ⟨a,r⟩ := pair
      rw [found] at rule
      have claims : f.ensures = [] := List.isEmpty_iff.mp rule
      simp only [Alias.pick,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at found
      obtain ⟨aa,_,rr,selected,eqA,eqR⟩ := found
      subst aa rr
      constructor
      · intro b pos obs world
        exact Alias.verified selected idx good claims pos (by intro h; contradiction)
      · intro _
        exact ⟨1,Alias.ticks r true,fun _ pos _ time _ _ => Alias.verified selected idx good claims pos (fun _ => time)⟩
    | none =>
      simp only [Shared.test,idx,Option.bind_some]
      rw [found] at rule
      cases chosen : lookup interfaces p f with
      | some a =>
        rw [chosen] at rule
        have claims : f.ensures = [] := List.isEmpty_iff.mp rule
        unfold lookup at chosen
        have found := List.find?_some chosen
        obtain ⟨r,selectOk⟩ := Option.isSome_iff_exists.mp found
        constructor
        · intro b pos obs world
          exact Shared.verified selectOk idx good claims pos (by intro h; contradiction)
        · intro _
          exact ⟨1,3,fun _ pos _ time _ _ => Shared.verified selectOk idx good claims pos (fun _ => time)⟩
      | none =>
        simp only [chosen,Bool.and_eq_true,Option.isSome_iff_exists] at rule
        obtain ⟨post,cost,measured⟩ := rule
        let atCost := fun w => (⟨i,args,⟨cost.ticks,cost.depth⟩,0,next,w,input⟩ : VC.Input)
        have rectangle (obs : HostBox.Obs) (world : Effects.World) (b : Budget) (pos : 0 < b.depth) :=
          VC.Depth.rectangle (a := atCost world) (obs := obs)
            (post := VC.Package.promises args) decl hosts (VC.Depth.promises args)
            (generate read idx fn measured good (.inr post) (Nat.le_refl _) (Nat.le_refl _)) b pos
        exact ⟨fun b pos obs w => (rectangle obs w b pos).1,fun _ =>
          ⟨cost.depth,cost.ticks,fun b pos d t obs w => (rectangle obs w b pos).2 d t⟩⟩

#print axioms handoff
#print axioms individual
end Makoto.S1.HostReserve.Shared.Delegated
