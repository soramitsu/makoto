import EffectLookupRows
import IntegratedMachine

/- The decoder selects the program, so no caller-supplied row identifier or
   call arguments occur in the hypotheses. The operational result is for the
   normalized execution body. Concrete linkage requires the separate bridge. -/
namespace NiuePay.IntegratedDispatch
open InnerHandlers InnerPaths InnerEntry InnerRealized InnerChain InnerJoin
open InnerCleanup InnerCompletion EffectExecution IntegratedMachine
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

variable {α β A B S T : Type} {r : Runtime α β}

/-- Only the selected body and the incoming arguments need to be matched.
    A concrete execution must induce a finite sequence of translated steps,
    including the projected effects of any pending exception. -/
def Matches (v : View r A B S T) (name : String) (p : EffectProgram.Pair)
    (args : List Scalar.Arg) (input : Store (World α)) : Prop :=
  ∀ pre post, r.state pre = input → r.flag pre = false → r.call name args pre post →
    ∃ final, Steps v.implementation ([.execute p.c],.normal,v.load args pre) ([],final) ∧
      v.decode final = some (result r post)

theorem realizes (v : View r A B S T) (name : String) (p : EffectProgram.Pair)
    (args : List Scalar.Arg) (input : Store (World α)) (h : Matches v name p args input) :
    EffectLookup.Realizes v name p args input := by
  intro pre post state clear call
  obtain ⟨final,steps,ok⟩ := h pre post state clear call
  rwa [(exactRun _ _ _ _).mp steps]

theorem selected (a : Environment α) (j : Fin 3909) (s t : Store (World α)) (i : Nat)
    (hit : run a j s true = (t,.out (.call i))) (entry : fetch a j) :
    run a j s false = (t,.out (.call i)) ∧
    ∃ (bound : i < (decoder j).count),
      (labels InnerJoin.inventory)[(decoder j).offset+i]? = some (tag (decoder j) i) ∧
      ∃ (ok : OperandSites.atCall (InnerJoin.lookup (decoder j) ⟨i,bound⟩) a.regs),
        ∃ args e, args.length = (InnerJoin.lookup (decoder j) ⟨i,bound⟩).program.2.length ∧
        (∀ side, OperandSites.evaluate (InnerJoin.lookup (decoder j) ⟨i,bound⟩) a.regs ok side =
          some (.invoke args)) ∧
        InnerExitIndex.exits[(decoder j).offset+i]? = some e ∧
        (EffectLookup.Prior j ∨ ∃ p, ((decoder j).target,p) ∈ EffectProgram.batches.flatten ∧
          ∀ {β A B S T : Type} {c : Runtime α β} (v : View c A B S T),
            (∀ pre, c.state pre = t → c.flag pre = false →
              (∀ n, IntegratedMachine.observe v.state
                  (ticks v.implementation ([.execute p.c],.normal,v.load args pre) n) =
                ticks v.sail ([.execute p.sail],.normal,v.initial args t) n) ∧
              ∃ final, Steps v.implementation ([.execute p.c],.normal,v.load args pre) ([],final) ∧
                EffectProgram.project v.state final =
                  EffectProgram.run v.sail p.sail (v.initial args t)) ∧
            (Preserves c → Tracks c (decoder j).target → Matches v (decoder j).target p args t →
              After c (Meaning v) (decoder j).target args t e)) := by
  obtain ⟨path,bound,label,ok,args,e,len,values,atExit,pick⟩ :=
    EffectLookup.dispatch a j s t i hit entry
  refine ⟨path,bound,label,ok,args,e,len,values,atExit,?_⟩
  rcases pick with earlier | ⟨p,mem,after⟩
  · exact .inl earlier
  refine .inr ⟨p,mem,?_⟩
  intro β A B S T c v
  constructor
  · intro pre state clear
    obtain ⟨traces,⟨final,steps⟩,endState⟩ := corpus v.models _ p mem (v.load args pre)
    rw [v.loaded args pre clear,state] at traces endState
    exact ⟨traces,final,steps,endState _ steps⟩
  · intro law graph matchCall
    exact after v law graph (realizes v _ _ _ _ matchCall)

#print axioms realizes
#print axioms selected
end
end NiuePay.IntegratedDispatch
