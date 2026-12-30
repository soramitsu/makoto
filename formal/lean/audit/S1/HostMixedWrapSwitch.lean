import HostMixedWrapOption

/-! Unwrap the actual optional handle. Refusal returns status two.
    Grant retains the registered mutex as a shared argument for the
    following counter constructor. The ambient driver still decides
    when these concrete transitions are used. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap
open Offset.Alone
variable {p : Schema.Program} {obs : Machine.Obs} {g : Schema.Func}
    {req : HostBox.Request obs} {r : Sample obs} {x : Second obs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial obs} {j : Constructor.Request}

theorem holes (h : Context p req r x q addr cap)
    (made : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = instruction) :
    let u := publishedAt p req (node req r x q addr y) j
    hole u 11 = true ∧ hole u 10 = true ∧ hole u 12 = true := by
  have width : 30 < r.parent.locals.length :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (layout h.first
      (Bool.and_eq_true_iff.mp h.ready).1).2.1).1
  have clean (i : Nat) (lo : 10 ≤ i) (hi : i ≤ 12) : j.rest.locals[i]? = some empty := by
    apply (Constructor.prepared made).clean
    change (payload r x addr y).locals[i]? = some empty
    simp [payload,tested,stored,got,pair,result,port,before,Reader.receive,Reader.put,
      EchoReceive.put,prepared h.first.shape.ready,fresh,show i < r.parent.locals.length by omega,
      show 7 ≠ i by omega,show 6 ≠ i by omega,show 5 ≠ i by omega,show 4 ≠ i by omega,
      show 3 ≠ i by omega,show 2 ≠ i by omega,show 1 ≠ i by omega,show 0 ≠ i by omega]
  dsimp only
  simp only [hole,publishedAt,Constructor.result,published,registered,which,store,HostBox.commit,
    Machine.put,clean 11 (by decide) (by decide),clean 10 (by decide) (by decide),
    clean 12 (by decide) (by decide)]
  exact ⟨rfl,rfl,rfl⟩

def yes (code : Raw.Block) (n : Nat) (u : Node obs) :=
  CellStep.installed u (OptionStep.frame code 13 (n+3)) .mutex (Mutex.handle 1)

theorem switched {b : Raw.Budget} (h : Context p req r x q addr cap) (ok : acceptsOption p = true)
    (filled : Filled p r x y) (d : Driver obs)
    (time : (position r x q y).ticks+1 < req.budget.steps)
    (paid : (position r x q y).ticks+2+(if req.oracle req.next then 3 else 2) ≤
      b.steps) :
    let a := node req r x q addr y
    let n := a.ctrl.ticks+2
    ∃ j, make p req.budget a = some j ∧
      let u := publishedAt p req a j
      (resume p req a j).tasks.read 1 = some (.live 10 u) ∧
      u.data.next = req.next+1 ∧
      if req.oracle req.next then
        unwrap p b u .mutex = some (yes (code r x q) n u,none) ∧
        (yes (code r x q) n u).aux 12 = some (.shared (.mutex 1))
      else
        ∃ v, unwrap p b u .mutex = some (v,some (number 2 .U8)) ∧
          v.ctrl.ticks = n+2 ∧ v.aux 9 = none := by
  obtain ⟨checked,_,_,_,scan,_⟩ := sites h ok
  obtain ⟨j,which,cell,pair⟩ := registeredPair h checked filled time d
  let u := publishedAt p req (node req r x q addr y) j
  have fit := loaded h ok filled pair.parsed
  have pos := positionAfter h checked time j
  obtain ⟨_,_,_,_,_,layout⟩ := OptionStep.scanned scan
  have answer : u.aux 9 = some (.optional
      (if req.oracle req.next then some (.shared (.mutex 1)) else none)) := by
    have reply := pair.reply
    rw [ticket,cell] at reply
    exact reply
  refine ⟨j,pair.parsed,?_,pair.draw,?_⟩
  · rw [resume,if_pos (show (node req r x q addr y).ctrl.ticks+1 < req.budget.steps from time)]
    exact pair.active
  split
  next grant =>
    rw [if_pos grant] at answer paid
    obtain ⟨bind,tmp,dst⟩ := holes h pair.parsed which
    have path := OptionStep.grant fit pos layout paid
    exact ⟨(unwrapOk (h := Mutex.handle 1) path pair.separate answer rfl
      (by decide) bind tmp dst).1,rfl⟩
  next deny =>
    rw [if_neg deny] at answer paid
    have path := OptionStep.refuse (b := b) fit pos layout paid
    exact ⟨_,(unwrapDenied path pair.separate answer (by intro;contradiction)).1,rfl,rfl⟩

#print axioms holes
#print axioms switched
end Reader.Limit.Decision.FirstWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
