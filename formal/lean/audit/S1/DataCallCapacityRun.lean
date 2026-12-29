import DataCallCapacityPath
import DataCallCapacityWire

/-! Result and budget from the decoded caller, including conservation
    and all declared loan lengths from the general safety theorem. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Capacity
open Exchange (span byte wordTy dst)

variable (a : Input) (b : Budget)

theorem certified (n : Nat) :
    (∀ q, Represents wire q ↔ q = p) ∧
    ((∃ out, entryAt 256 wire 2 a.values b n = .success out ∧
        Ensures p 2 a.values b n out ∧ Lengths p entry a.values out) ∨
      ∃ why k ticks, entryAt 256 wire 2 a.values b n = .rejected why k ticks ∧
        why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) :=
  ⟨uniqueAt decoded,placesFromBytesAt (code := body) decoded accepted rfl rfl a.admissible
    (fun _ _ began => obligations a b began)⟩

theorem shaped {m : Store} (h : typed p entry m = true) :
    engine.shape p entry (state b m) = true :=
  (bootShape (p := p) (f := entry) (fid := 2) (b := b) (g := entry) (input := noInput) rfl).trans h

local macro "typeFrame" : tactic => `(tactic |
  simp [typed,entry,Input.measured,Input.queried,Input.guarded,Input.final,Input.frame,
    size,number,octet,wordTy,byte,bit,fits,byteOk])

theorem shapeMeasured : engine.shape p entry (state b a.measured) = true := by
  apply shaped
  typeFrame
  exact ⟨a.vectorFits true a.bound,inputSize (Nat.lt_of_le_of_lt a.bound a.small)⟩

theorem shapeQueried : engine.shape p entry (state b a.queried) = true := by
  apply shaped
  typeFrame
  exact ⟨a.vectorFits true a.bound,inputSize (Nat.lt_of_le_of_lt a.bound a.small),inputSize a.small⟩

theorem shapeGuarded : engine.shape p entry (state b a.guarded) = true := by
  apply shaped
  typeFrame
  exact ⟨a.vectorFits true a.bound,inputSize (Nat.lt_of_le_of_lt a.bound a.small),inputSize a.small⟩

theorem shapeFinal : engine.shape p entry (state b a.final) = true := by
  apply shaped
  typeFrame
  exact ⟨a.vectorFits true a.validResult,inputSize (Nat.lt_of_le_of_lt a.bound a.small),inputSize a.small⟩

theorem complete : engine.finish p entry (state b a.final) (bit a.room) = true := by
  have back : loansOf entry = [(0,some dst)] := rfl
  have views : viewsOf entry = [] := rfl
  have fn : p.fns[2]? = some entry := rfl
  have ty : entry.locals[0]? = some ⟨.Source "v" 0,.Vec byte,false,false,span⟩ := rfl
  have ret : entry.ret = Ty.Bool := rfl
  change Calls.finish p _ _ = _
  simp [Calls.finish,state,boot,Input.final,Input.frame,seen,views,back,fn,ret,intact,ty,size,Value.owners,
    Kind.owns,number,bit,Value.live,Value.every,filled,fits,octet,a.vectorFits false a.validResult]
  exact a.vectorLive a.result

variable {c z : Config Window} {s t : State} {n : Nat} {adv : Advice}

theorem turn (room : spent machine b c = false)
    (next : (step machine p b adv c).status = .running)
    (pc : (step machine p b adv c).state = z)
    (effect : effectAt machine engine p entry s c.live.stack = .ok {data := t,advice := adv})
    (okay : engine.shape p entry t = true) :
    drive machine engine p entry b (n+1) c s =
      (drive machine engine p entry b n z t).before {data := t,advice := adv} := by
  simp only [drive,room,Bool.false_eq_true,if_false,effect,okay,if_true,next,pc]

theorem enough {k : Nat} (lt : k < 3) (gas : k < b.steps) :
    spent machine b (cfg k) = false ∧ (step machine p b {} (cfg k)).status = .running := by
  have pc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have fn : p.fns[0]? = some readCap := rfl
  have none : readCap.body = none := rfl
  rcases pc with rfl | rfl | rfl <;>
    simp [spent,cfg,step,dispatch,machine,Raw.advance,body,fetch,locking,plan,atom,invoke,fn,none,act,stop] <;>
    (try split) <;> simp_all <;> omega

theorem decideArm (gas : 3 < b.steps) :
    spent machine b (cfg 3) = false ∧
    (step machine p b {condition := a.room} (cfg 3)).status = .running := by
  have ok : ¬ b.steps < 4 := by omega
  simp [cfg,step,spent,dispatch,machine,Raw.advance,body,fetch,locking,plan,ok,act,moving]
  omega

theorem enterPush (gas : 4 < b.steps) :
    spent machine b (arm true 0) = false ∧
    (step machine p b {} (arm true 0)).status = .running := by
  have ok : ¬ b.steps < 5 := by omega
  have fn : p.fns[1]? = some push := rfl
  have none : push.body = none := rfl
  simp [arm,step,spent,dispatch,machine,Raw.advance,add,fetch,locking,plan,invoke,fn,none,ok,act]
  omega

theorem endFull (gas : 4 < b.steps) :
    drive machine engine p entry b (n+1) (arm false 0) (state b a.final) =
      .success ⟨arm false 1,state b a.final,bit a.room,[{}],[state b a.final]⟩ := by
  have room : spent machine b (arm false 0) = false := by
    simp [arm,spent,machine,Raw.advance,keep]; omega
  have pc : step machine p b {} (arm false 0) = ⟨.ret,.returned,arm false 1⟩ := by
    have ok : ¬ b.steps < 5 := by omega
    simp [arm,step,dispatch,machine,Raw.advance,keep,fetch,locking,plan,ok,act]
  have done : effectAt machine engine p entry (state b a.final) (arm false 0).live.stack =
      .ok {data := state b a.final,result := some (bit a.room)} := finish a b
  simp only [drive,room,Bool.false_eq_true,if_false,pc,done,shapeFinal,if_true,complete]

theorem endSpare (gas : 5 < b.steps) :
    drive machine engine p entry b (n+1) (arm true 1) (state b a.final) =
      .success ⟨arm true 2,state b a.final,bit a.room,[{}],[state b a.final]⟩ := by
  have room : spent machine b (arm true 1) = false := by
    simp [arm,spent,machine,Raw.advance,add]; omega
  have pc : step machine p b {} (arm true 1) = ⟨.ret,.returned,arm true 2⟩ := by
    have ok : ¬ b.steps < 6 := by omega
    simp [arm,step,dispatch,machine,Raw.advance,add,fetch,locking,plan,ok,act]
  have done : effectAt machine engine p entry (state b a.final) (arm true 1).live.stack =
      .ok {data := state b a.final,result := some (bit a.room)} := finish a b
  simp only [drive,room,Bool.false_eq_true,if_false,pc,done,shapeFinal,if_true,complete]

def cost : Nat := if a.room then 6 else 5

def result : Good :=
  let t := state b a.final
  ⟨arm a.room (if a.room then 2 else 1),t,bit a.room,
    ([{},{},{},{condition := a.room}] : List Advice) ++ (if a.room then ([{},{}] : List Advice) else ([{}] : List Advice)),
    [state b a.measured,state b a.queried,state b a.guarded,state b a.guarded] ++
      (if a.room then [t,t] else [t])⟩

theorem beforeArm (depth : 0 < b.depth) (gas : 3 < b.steps) (n : Nat) :
    entryAt 256 wire 2 a.values b (n+4) =
      ((((drive machine engine p entry b n (arm a.room 0) (state b a.guarded)).before
         {data := state b a.guarded,advice := {condition := a.room}}).before
         {data := state b a.guarded}).before {data := state b a.queried}).before {data := state b a.measured} := by
  have len := enough b (k := 0) (by decide) (by omega)
  have cap := enough b (k := 1) (by decide) (by omega)
  have cmp := enough b (k := 2) (by decide) (by omega)
  have branch := decideArm a b gas
  rw [entryRead decoded,starts (begins a depth)]
  change drive machine engine p entry b (n+3+1) (cfg 0) (state b a.initial) = _
  rw [turn b (n := n+2+1) len.1 len.2 (guardStep b (by decide)) (measure a b) (shapeMeasured a b),
      turn b (n := n+1+1) cap.1 cap.2 (guardStep b (by decide)) (queried a b) (shapeQueried a b),
      turn b (n := n+1) cmp.1 cmp.2 (guardStep b (by decide)) (compare a b) (shapeGuarded a b),
      turn b (n := n) branch.1 branch.2 (choose b branch.2) (test a b) (shapeGuarded a b)]

theorem completed (depth : 0 < b.depth) (gas : cost a ≤ b.steps) (n : Nat) :
    entryAt 256 wire 2 a.values b (n+cost a) = .success (result a b) := by
  cases which : a.room with
  | false =>
    have price : cost a = 5 := by simp [cost,which]
    rw [price] at gas ⊢
    rw [show n+5 = n+1+4 by omega,beforeArm a b depth (by omega),which,← (unchanged a which).2,
      endFull a b (by omega)]
    simp [Outcome.before,result,which,(unchanged a which).2]
  | true =>
    have price : cost a = 6 := by simp [cost,which]
    rw [price] at gas ⊢
    have go := enterPush b (by omega)
    rw [show n+6 = n+1+1+4 by omega,beforeArm a b depth (by omega),which,
      turn b (n := n+1) go.1 go.2 (armStep b) (pushed a b which) (shapeFinal a b),endSpare a b (by omega)]
    simp [Outcome.before,result,which]

/-- The flag is the actual strict comparison. Full vectors take five
    ticks and retain their contents, including zero-capacity vectors.
    A push takes one extra tick and retains identity and capacity. -/
theorem total (depth : 0 < b.depth) (gas : cost a ≤ b.steps) (fuel : cost a ≤ n) :
    ∃ out, entryAt 256 wire 2 a.values b n = .success out ∧
      Ensures p 2 a.values b n out ∧ Lengths p entry a.values out ∧
      out.state.ticks = cost a ∧ out.value = bit a.room ∧
      out.memory.live.store.locals[0]? = some (a.vector a.result) ∧
      (a.xs.length = a.cap → out.value = bit false ∧ a.result = a.xs ∧ out.state.ticks = 5) ∧
      (a.xs.length < a.cap → out.value = bit true ∧ a.result = a.xs ++ [a.x] ∧ out.state.ticks = 6) := by
  have ran := completed a b depth gas (n-cost a)
  rw [Nat.sub_add_cancel fuel] at ran
  rcases (certified a b n).2 with ⟨out,success,post,len⟩ | ⟨_,_,_,bad,_⟩
  · rw [ran] at success
    cases success
    refine ⟨_,ran,post,len,?_,rfl,rfl,?_,?_⟩
    · cases which : a.room <;> simp [cost,result,which,arm]
    · intro eq
      have no : a.room = false := by simp [Input.room,eq]
      simp [result,arm,Input.result,no]
    · intro lt
      have yes : a.room = true := by simp [Input.room,lt]
      simp [result,arm,Input.result,yes]
  · rw [ran] at bad; cases bad

#print axioms certified
#print axioms completed
#print axioms total

end Capacity
end Makoto.S1.Raw.Full.Calls.Separation.Generic
