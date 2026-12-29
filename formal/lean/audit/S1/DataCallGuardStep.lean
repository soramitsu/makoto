import DataCallGuardLoop

/-! Preservation across every ordinary step. Carry unequal indices
    through local computations, immediate operations and ordinary calls. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {sites : List Site} {u : Stage} {x : Stmt} {f : Func}
  {c z : Config Window} {b : Budget} {s t : State} {d : Change}
  {k : Spine Window} {next : Window} {n : Nat}

theorem readOnly {m u : Store} {v : Value} {a : Operand}
    (safe : reads a = true) (ok : readOperand m a = some (v,u)) : u = m := by
  cases a with
  | Copy => exact (copied ok).1
  | Const =>
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    exact ok.choose_spec.2.2.symm
  | Move => contradiction

theorem computes {m u : Store} {v : Value} {r : Rvalue}
    (safe : unchanged r = true) (ok : compute m r = .ok (v,u)) : u = m := by
  cases r <;> try contradiction
  case Use | Coerce =>
    exact readOnly safe (mustOk.mp ok)
  case Unary =>
    simp only [compute,bindOk,mustOk,pureOk,Prod.exists,Prod.mk.injEq] at ok
    obtain ⟨_,_,got,_,_,rfl,rfl⟩ := ok
    exact readOnly safe got
  case Binary =>
    simp only [unchanged,Bool.and_eq_true] at safe
    simp only [compute,bindOk,mustOk,pureOk,Prod.exists,Prod.mk.injEq] at ok
    obtain ⟨_,_,got,_,_,second,_,_,rfl,rfl⟩ := ok
    exact (readOnly safe.2 second).trans (readOnly safe.1 got)
  all_goals
    simp only [compute,bindOk,mustOk,reqOk,pureOk,Prod.mk.injEq] at ok
    grind

theorem preserved {i j h : Nat} {r : Rvalue} (active : Distinct s.live.store i j)
    (left : i ≠ h) (right : j ≠ h) (stable : unchanged r = true)
    (ok : perform p s (.Let h r) = .ok d) :
    d.advice = {} ∧ Distinct d.data.live.store i j := by
  simp only [perform,inside,Full.perform,bindOk,mustOk,pureOk,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,⟨_,_,read,_,put,rfl⟩,rfl⟩ := ok
  have same := computes stable read
  cases same
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  have wrote := (assignSlot put).2
  obtain ⟨x,y,first,second,both⟩ := active
  exact ⟨rfl,x,y,(Static.slotNe wrote left).trans first,(Static.slotNe wrote right).trans second,both⟩

theorem paid (all : All p sites) (code : Code p sites c.live.fid u (x::machine.rest next))
    (active : Active s.live.store u) (tail : Tail p sites c.live.fid u k)
    (prior : c.saved.length = s.saved.length) (ok : perform p s x.kind = .ok d) :
    let ev := act machine b
      {c with live := {c.live with stack := .block next :: k, waited := false}, ticks := c.ticks+1}
      (plan p d.advice x)
    ev.status = .running → Saved p sites f b ev.state d.data c.saved →
      ev.state.saved.length = d.data.saved.length → InvAt p sites f b ev.state d.data := by
  dsimp only
  intro running saved height
  cases code with
  | ordinary _ below later =>
    exact acting (cons.mpr ⟨later,tail⟩) saved height (planned all below)
  | keep left right stable later =>
    obtain ⟨advice,same⟩ := preserved active left right stable ok
    rw [advice] at saved ⊢
    exact ⟨⟨_,later,same,tail⟩,saved⟩
  | @carry cross i j targetId _ _ _ xs dst gs stable _ _ later =>
    simp only [protects,Bool.and_eq_true,Option.isSome_iff_exists,decide_eq_true_eq] at stable
    obtain ⟨⟨g,target⟩,left,right⟩ := stable
    cases body : g.body with
    | none =>
      have keep : keeps p i j dst targetId xs = true := by simp [keeps,target,body,left,right]
      obtain ⟨proceed,same⟩ := carried active keep ok
      simp only [plan,proceed] at saved ⊢
      exact ⟨⟨_,later,same,tail⟩,saved⟩
    | some block =>
      obtain ⟨callOk,advice⟩ := ordinaryCall target body ok
      simp only [plan,invoke,advice,target,body,Bool.false_eq_true,if_false,act] at running saved ⊢
      split at running
      · contradiction
      · rename_i room
        rw [if_neg room] at saved ⊢
        exact ⟨safe (opened (all _ _ _ target body)),stackSaved.mpr
          ⟨parked active left right callOk prior rfl tail later,saved⟩⟩
  | guarded _ _ later =>
    exact acting (cons.mpr ⟨later,tail⟩) saved height (invoking all)
  | letCompare left right later =>
    obtain ⟨advice,test⟩ := compared left right ok
    rw [advice] at saved ⊢
    exact ⟨⟨_,later,test,tail⟩,saved⟩
  | @split positive _ _ _ _ _ _ _ _ pass fail later =>
    obtain ⟨flag,advice,slot,unchanged⟩ := branch ok
    rw [advice] at saved ⊢
    change Current _ _ _ d.data.live.store _ ∧ _
    rw [unchanged]
    simp only [Active] at active
    cases positive <;> cases flag
    · exact ⟨⟨_,pass,active slot,cons.mpr ⟨later,tail⟩⟩,saved⟩
    · exact ⟨⟨_,fail,trivial,cons.mpr ⟨later,tail⟩⟩,saved⟩
    · exact ⟨⟨_,fail,trivial,cons.mpr ⟨later,tail⟩⟩,saved⟩
    · exact ⟨⟨_,pass,active slot,cons.mpr ⟨later,tail⟩⟩,saved⟩

  | fork left right later =>
    obtain ⟨flag,advice,_,unchanged⟩ := branch ok
    rw [advice] at saved ⊢
    change Current _ _ _ d.data.live.store _ ∧ _
    rw [unchanged]
    have back := crossing later tail
    cases flag
    · exact ⟨⟨_,right,active,back⟩,saved⟩
    · exact ⟨⟨_,left,active,back⟩,saved⟩
  | forkLast left right later =>
    obtain ⟨flag,advice,_,unchanged⟩ := branch ok
    rw [advice] at saved ⊢
    change Current _ _ _ d.data.live.store _ ∧ _
    rw [unchanged]
    cases flag
    · exact ⟨⟨_,right,active,Back.done (cons.mpr ⟨later,tail⟩)⟩,saved⟩
    · exact ⟨⟨_,left,active,Back.done (cons.mpr ⟨later,tail⟩)⟩,saved⟩

  | control valid arms later =>
    exact controlStep (b := b)
      (c := {c with live := {c.live with stack := .block next :: k, waited := false}, ticks := c.ticks+1})
      active (crossing later tail) valid arms ok running saved height
  | controlLast valid arms later =>
    exact controlStep (b := b)
      (c := {c with live := {c.live with stack := .block next :: k, waited := false}, ticks := c.ticks+1})
      active (Back.done (cons.mpr ⟨later,tail⟩)) valid arms ok running saved height

private theorem emptyBlock {w : Window} (found : machine.fetch w = none) :
    machine.rest w = [] := by
  have view := machine.current w
  rw [found] at view
  cases hh : machine.rest w <;> simp_all [uncons]

theorem advance (all : All p sites) (prior : InvAt p sites f b c s)
    (both : Synced b c s) (go : Go machine engine p f b c s d) :
    InvAt p sites f b (step machine p b d.advice c).state d.data := by
  obtain ⟨cur,held⟩ := prior
  have saved := continued held both.1 go
  have height := (synced both go).1
  revert saved height
  have ok := go.1
  have ran := go.2.2.1
  match top : c.live.stack with
  | [] =>
    rw [top] at ok
    contradiction
  | .block w::k =>
    rw [top] at cur
    obtain ⟨u,code,active,tail⟩ := cur
    simp only [step,top,dispatch] at ran ⊢
    simp only [top,effectAt] at ok
    cases found : machine.fetch w with
    | none =>
      rw [emptyBlock found] at code
      rw [found] at ok
      cases ok
      exact fun saved _ => ⟨popped code active tail,saved⟩
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at ran ok
      rw [fetched found] at code
      simp only [fetch] at ran ⊢
      split at ran
      · contradiction
      · rename_i wait
        rw [if_neg wait]
        split at ran
        · contradiction
        · rename_i ticks
          rw [if_neg ticks]
          exact paid all code active tail both.1 ok ran
  | .loop l q first::k =>
    rw [top] at cur ok
    simp only [step,top,dispatch] at ran ⊢
    rcases cur with unguarded | ⟨i,j,active,cycle,back⟩
    · have plain : Stack p sites c.live.fid c.live.stack := by rw [top]; exact unguarded
      obtain ⟨seen,rest⟩ := cons.mp unguarded
      simp only [Plain] at seen
      cases q <;> simp only [phaseStep]
      case top =>
        split
        · exact fun saved _ => ⟨safe plain,saved⟩
        · exact fun saved _ => ⟨safe (cons.mpr ⟨seen.1,cons.mpr ⟨seen,rest⟩⟩),saved⟩
      case head =>
        split
        · exact fun saved _ => ⟨safe plain,saved⟩
        · split
          · exact fun saved _ => ⟨safe (cons.mpr ⟨seen.2,cons.mpr ⟨seen,rest⟩⟩),saved⟩
          · exact fun saved _ => ⟨safe rest,saved⟩
      case body => exact fun saved _ => ⟨safe (cons.mpr ⟨seen,rest⟩),saved⟩
    · exact fun saved _ => turning active cycle back ok ran saved

theorem along (all : All p sites) (prior : InvAt p sites f b c t) (both : Synced b c t)
    (path : Live machine engine p f b n c t z s) : InvAt p sites f b z s := by
  induction path with
  | here => exact prior
  | more go _ ih => exact ih (advance all prior both go) (synced both go)

theorem trace {fid : Nat} {args : List Value} {m : Store} {input : Oracle}
    (all : All p sites) (begins : Begins p fid args b f c m)
    (path : Live machine engine p f b n c (boot f fid m b input) z s) :
    InvAt p sites f b z s := by
  have sync : Synced b c (boot f fid m b input) := bootSynced (input := input) begins.1 begins.2.2.1
  have first := begins.2.2.1
  simp only [beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at first
  obtain ⟨g,here,code,body,rfl⟩ := first
  exact along all ⟨safe (opened (all _ _ _ here body)),by simp [Saved]⟩ sync path

#print axioms preserved
#print axioms paid
#print axioms advance
#print axioms trace
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
