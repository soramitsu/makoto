import DataCallGuardFlowCall

/-! Each successful instruction advances the proof on the same live
    block. The branch flag comes from the machine's own comparison.
    Neither side can assume a fact available only on the other side. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {routes : Routes} {p : Program} {s t : State} {d e : Change} {i j k h n : Nat}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {a : StmtKind}
    {m : Store} {b : Budget} {f g : Func} {c z : Config Window}
    {pairs : List (Nat × Nat)} {yes no : Block} {positive : Bool}

open Facts (prune)
variable {sites : List Site} {fid : Nat} {u v out : Pairs} {mark : Mark}
    {l : Loop} {phase : Phase} {sp : Spine Window} {w next : Window} {x : Stmt}

theorem basic (ok : localOnly x.kind = true) (p : Program) (a : Advice) :
    localAction x.kind ∧ (plan p a x = .next ∨ ∃ trap, plan p a x = .fault trap) := by
  have pass : atom a = .next ∨ ∃ trap, atom a = .fault trap := by
    unfold atom; split <;> simp
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> try contradiction
  all_goals refine ⟨trivial,?_⟩
  all_goals simp only [plan] <;> first | exact pass | exact .inr ⟨_,rfl⟩ | split <;>
    first | exact pass | exact .inr ⟨_,rfl⟩

theorem paid (all : All p sites) (code : Code p sites c.live.fid routes u mark (x::machine.rest next) out)
    (valid : Facts.Valid s.live.store u) (flag : Flag s.live.store mark)
    (tail : Stack p sites c.live.fid routes out none sp)
    (prior : c.saved.length = s.saved.length) (ok : perform p s x.kind = .ok d) :
    let ev := act machine b
      {c with live := {c.live with stack := .block next :: sp, waited := false}, ticks := c.ticks+1}
      (plan p d.advice x)
    ev.status = .running → Saved p sites f b ev.state d.data c.saved →
      ev.state.saved.length = d.data.saved.length → InvAt p sites f b ev.state d.data := by
  let nextState := {c with live := {c.live with stack := .block next :: sp, waited := false}, ticks := c.ticks+1}
  intro ev running saved height
  dsimp only [ev] at running saved height ⊢
  clear ev
  cases code with
  | localOp atom later =>
    obtain ⟨ordinary,hit⟩ := basic atom p d.advice
    rcases hit with passed | ⟨_,fail⟩
    · rw [passed] at saved ⊢
      exact ⟨⟨_,none,Facts.localStep valid ordinary ok,trivial,_,.block (fun _ h => h) later tail⟩,saved⟩
    · rw [fail] at running; contradiction
  | @record _ _ _ i j h _ _ positive _ left right later =>
    obtain ⟨advice,test⟩ := compared left right ok
    have nextValid := Facts.localStep valid (by trivial) ok
    rw [advice] at saved ⊢
    exact ⟨⟨_,some (i,j,h,positive),nextValid,test,_,.block (fun _ h => h) later tail⟩,saved⟩
  | choose left right agree later =>
    obtain ⟨taken,adv,_,same⟩ := branch ok
    rw [adv] at saved ⊢
    have still : Facts.Valid d.data.live.store u := same.symm ▸ valid
    cases taken
    · exact ⟨⟨_,none,still,trivial,_,started right (.block agree.2 later tail)⟩,saved⟩
    · exact ⟨⟨_,none,still,trivial,_,started left (.block agree.1 later tail)⟩,saved⟩
  | @split _ _ a b' shared _ i j h _ _ _ _ _ positive left right agree later =>
    obtain ⟨taken,adv,slot,same⟩ := branch ok
    rw [adv] at saved ⊢
    have still : Facts.Valid d.data.live.store u := same.symm ▸ valid
    have add (eq : taken = positive) : Facts.Valid d.data.live.store ((i,j)::u) := by
      rw [same]
      unfold Facts.Valid
      rw [List.forall_mem_cons]
      subst taken
      exact ⟨flag slot,valid⟩
    cases positive <;> cases taken
    · exact ⟨⟨_,none,add rfl,trivial,_,started right (.block agree.2 later tail)⟩,saved⟩
    · exact ⟨⟨_,none,still,trivial,_,started left (.block agree.1 later tail)⟩,saved⟩
    · exact ⟨⟨_,none,still,trivial,_,started right (.block agree.2 later tail)⟩,saved⟩
    · exact ⟨⟨_,none,add rfl,trivial,_,started left (.block agree.1 later tail)⟩,saved⟩
  | direct target _ later =>
    exact direct (c := nextState) all target valid (.block (fun _ h => h) later tail) prior ok running saved
  | repeatLoop initial safe head body back later =>
    have keep := Facts.localStep valid (by trivial) ok
    simp [touched,prune] at keep
    exact ⟨⟨_,none,keep,trivial,_,.loop (fun _ h => List.mem_filter.mpr ⟨initial h,rfl⟩) safe head body back
      (.block (fun _ h => h) later tail)⟩,saved⟩
  | dispatch outputs choices agree later =>
    have still := Facts.localStep valid (by trivial) ok
    revert running saved height
    simp only [plan]
    split
    · intro running; contradiction
    · split
      · rename_i arm found
        intro _ saved _
        have mem := List.mem_of_getElem? found
        exact ⟨⟨_,none,still,trivial,_,started (choices arm mem)
          (.block (agree arm mem) later tail)⟩,saved⟩
      · intro running; contradiction
  | stop allowed | again allowed =>
    have still := Facts.localStep valid (by trivial) ok
    simp [touched,prune] at still
    revert running saved height
    simp only [plan,act]
    split
    · rename_i dest moved
      intro _ saved _
      refine ⟨⟨u,none,?_,trivial,redirect tail allowed (by simpa only [unwind] using moved)⟩,saved⟩
      exact subset (fun _ h => List.mem_filter.mpr ⟨h,rfl⟩) still
    · intro running; contradiction
  | ret =>
    simp only [plan] at running saved height ⊢
    split at running
    · contradiction
    · rename_i pass
      rw [if_neg pass] at saved height ⊢
      exact returned running saved height

#print axioms basic
#print axioms paid
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
