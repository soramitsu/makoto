import DataCallOriginStatements

/-! Function identifiers of control frames agree with those of data
    activations, including when a suspended caller resumes. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Origin
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Program} {f g : Func} {s : State} {b : Budget} {c : Config Window}
  {d : Change} {a : Advice}

def ids (c : Config Window) := c.live.fid :: c.saved.map Raw.Frame.fid

def Aligned (c : Config Window) (s : State) := ids c = s.tags.map Prod.fst

theorem current (ok : Aligned c s) : c.live.fid = s.live.fid :=
  (List.cons.inj ok).1

theorem entered {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec} {code : Block}
    (ok : perform p s (.Call dst (.Fn i) args ghosts) = .ok d)
    (fn : p.fns[i]? = some g) (body : g.body = some code) : d.data.live.fid = i := by
  simp only [perform,bindOk,mustOk,reqOk] at ok
  obtain ⟨_,_,_,_,ok⟩ := ok
  simp only [reach,bindOk,mustOk,fn,Option.some.injEq] at ok
  obtain ⟨j,found,ok⟩ := ok
  subst j
  have plain : opOf g = none := by simp [opOf,body]
  simp only [plain,output,readTarget,body,Option.isSome_some,Bool.true_or,if_true,
    Bool.false_eq_true,if_false] at ok
  simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ok
  rfl

theorem sameHeightAct {op : Op} (same : (act machine b c op).state.saved.length = c.saved.length) :
    ids (act machine b c op).state = ids c := by
  cases op <;> simp only [act] at same ⊢ <;> try rfl
  case jump => split <;> rfl
  case call =>
    split
    · rfl
    · rename_i room
      simp only [if_neg room,List.length_cons] at same
      omega
  case ret =>
    split
    · rfl
    · rename_i caller more saved
      simp only [saved,List.length_cons] at same
      omega

theorem sameHeight (same : (step machine p b a c).state.saved.length = c.saved.length) :
    ids (step machine p b a c).state = ids c := by
  match top : c.live.stack with
  | [] => simp only [step,top,dispatch]; rfl
  | .loop l q first::k =>
    simp only [step,top,dispatch]
    cases q <;> simp only [phaseStep]
    case body => rfl
    all_goals split <;> (try split) <;> rfl
  | .block w::k =>
    simp only [step,top,dispatch] at same ⊢
    cases found : machine.fetch w with
    | none => rfl
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at same
      simp only [fetch] at same ⊢
      split
      · rfl
      · split
        · rfl
        · rename_i first second
          rw [if_neg first,if_neg second] at same
          exact sameHeightAct same

theorem stays (prior : Aligned c s) (both : Synced b c s) (go : Go machine engine p f b c s d)
    (same : d.data.tags.map Prod.fst = s.tags.map Prod.fst) : Aligned (step machine p b d.advice c).state d.data := by
  have now := (synced both go).1
  have size := congrArg List.length same
  simp only [List.length_map,tagsLength] at size
  have height : (step machine p b d.advice c).state.saved.length = c.saved.length := by
    rw [now,both.1]; omega
  unfold Aligned
  rw [sameHeight height,same]
  exact prior

theorem stepAligned (prior : Aligned c s) (both : Synced b c s) (go : Go machine engine p f b c s d) :
    Aligned (step machine p b d.advice c).state d.data := by
  have still := stays prior both go
  obtain ⟨ok,_,running,none⟩ := go
  match top : c.live.stack with
  | [] => rw [top] at ok; contradiction
  | .loop l q first::k =>
    apply still
    rw [top] at ok
    cases q <;> simp only [effectAt] at ok
    case head =>
      simp only [engine,branch,bindOk,reqOk,pureOk] at ok
      obtain ⟨_,_,_,_,rfl⟩ := ok; rfl
    all_goals cases ok; rfl
  | .block w::k =>
    rw [top] at ok
    simp only [effectAt] at ok
    cases found : machine.fetch w with
    | none =>
      rw [found] at ok
      cases ok
      exact still rfl
    | some pair =>
      obtain ⟨⟨kind,site,span⟩,next⟩ := pair
      rw [found] at ok
      have ok : perform p s kind = .ok d := ok
      have within : ¬ c.ticks + 1 > b.steps := by
        have := unspent (.inl running)
        simp only [spent,top,found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not] at this
        omega
      rcases stackMoves ok with ⟨dst,i,args,ghosts,g,rfl,fn,sig,_,adv,_,_,x,eq⟩ |
        ⟨dst,i,args,ghosts,g,rfl,fn,body,adv,eq,_⟩ | ⟨arg,rfl,adv,deep⟩ | ⟨call,ret,eq,_⟩
      · obtain ⟨code,body⟩ := hasBody sig
        have frame : x.1 = i := by
          have tagEq : tag d.data.live = x := (List.cons.inj eq).1
          rw [← tagEq]
          exact entered ok fn body
        have move : ids (step machine p b d.advice c).state = i :: ids c := by
          revert running
          simp only [step,top,dispatch,found,fetch,adv,Bool.and_false,Bool.false_eq_true,if_false,within,
            planCall rfl fn body,act]
          split
          · simp
          · exact fun _ => rfl
        unfold Aligned at prior ⊢
        rw [move,eq,List.map_cons,frame,prior]
      · exact still (by rw [eq])
      · rcases deep with ⟨_,⟨v,some⟩,_⟩ | ⟨some,_,_,x,eq⟩
        · rw [none] at some; contradiction
        have plan' : plan p {} ⟨.Return arg,site,span⟩ = .ret := rfl
        cases saved : c.saved with
        | nil =>
          have len := both.1
          rw [saved,List.length_nil] at len
          exact absurd (List.eq_nil_of_length_eq_zero len.symm) some
        | cons y ys =>
          have move : (step machine p b d.advice c).state = ⟨y,ys,c.ticks+1⟩ := by
            simp only [step,top,dispatch,found,fetch,adv,Bool.and_false,Bool.false_eq_true,if_false,within,
              plan',act,saved]
          rw [move]
          simp only [Aligned,ids,saved,eq,List.map_cons,List.cons.injEq] at prior
          exact prior.2
      · exact still (by rw [eq])

#print axioms stepAligned

end Makoto.S1.Raw.Full.Calls.Separation.Origin
