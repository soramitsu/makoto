import DataStreamGoals

/-! Every possible byte and EOF can be returned. Thus proving the
    generated obligations entails every original ensures clause for
    every one of these answers. There are no exclusive parameters, so
    the clauses cannot distinguish final stores. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Source
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

variable {bs : List UInt8} {p : Schema.Program} {q : Plan} {t : Packet}

theorem allValues (ok : inspect bs = some (p,q,t)) (goals : Generated.AllGoals p t) :
    ∃ f, p.fns[q.fid]? = some f ∧ ∀ m, Follows p m → ∀ s x,
      @Promises m p f [] s (byteValue x) := by
  have run := (prepare ok).reader
  have info := Series.checked run
  obtain ⟨f,code,index,body,args,requires,_⟩ := info.body
  refine ⟨f,index,?_⟩
  intro m eqs s x
  letI : Meaning := m
  let b : Budget := ⟨q.cost,1⟩
  have paid : q.paid b q.cost := ⟨Nat.one_pos,Nat.le_refl _,Nat.le_refl _⟩
  obtain ⟨out,hit,answer⟩ := Series.complete run paid (fun _ => x)
  have post := (packages ok goals m eqs).1
  have adm : Static.Admissible p f [] := by constructor <;> simp [args]
  have pre : Requires p f [] := by simp [Requires,Within,requires]
  have entry : Calls.enter p q.fid [] b q.cost (fun _ => x) = .success out := by
    rw [streamedEntry,info.read] at hit
    exact hit
  have safe := (post q.fid f code [] (fun _ => x) index body adm pre).1 b q.cost
  rw [entry] at safe
  rcases safe with ⟨_,same,valid,_⟩|⟨_,_,bad⟩
  · cases same
    rw [answer.value] at valid
    have sameStore : Goal.finals f (Goal.inputs []) out.memory.live.store =
        Goal.finals f (Goal.inputs []) s := by
      funext i
      simp [Goal.finals,Goal.exclusive,args]
    unfold Promises Goal.Post at valid
    rw [sameStore] at valid
    exact valid
  · contradiction

/-- Recover the promises and the precise execution in both interpreters
    from the same checks, at the exact threshold and above. -/
theorem execution {obs : HostBox.Obs} (ok : inspect bs = some (p,q,t))
    (goals : Generated.AllGoals p t) (a : HostBox.Request obs)
    (entry : a.fid = q.fid) (args : a.args = []) (paid : q.paid a.budget a.fuel) :
    ∃ f out, p.fns[q.fid]? = some f ∧
      streamedEntry bs q.fid [] a.budget a.fuel a.input = .success out ∧
      HostReserve.entry bs a = Series.image p a out ∧
      Answered p q a.budget a.fuel a.input out ∧
      ∀ m, Follows p m → @Promises m p f [] out.memory.live.store out.value := by
  obtain ⟨_,out,hit,answer,reserve⟩ :=
    (Series.both (prepare ok).reader a entry args).resolve_right fun short => short.1 paid
  obtain ⟨f,index,all⟩ := allValues ok goals
  refine ⟨f,out,index,hit,reserve,answer,?_⟩
  intro m eqs
  rw [answer.value]
  exact all m eqs _ _

#print axioms allValues
#print axioms execution
end Makoto.S1.Raw.Full.Calls.Series.Source
