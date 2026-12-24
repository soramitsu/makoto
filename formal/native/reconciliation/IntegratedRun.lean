import IntegratedRows
import IntegratedRegisters
import IntegratedMemoryExtracted

/-! Compose the symbolically read prologue and main-loop projections.
    Register roles are distinct. The model assumes the same option is
    selected across stages and no intervening register changes. -/
namespace NiuePay.IntegratedRun
open IntegratedMemory IntegratedCursor IntegratedStage IntegratedStart IntegratedStore
     IntegratedStream IntegratedAddresses IntegratedFootprint IntegratedRegisters
     IntegratedRows
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {σ ε : Type}

def runRows (p : Plan) (c : Config) (d : Driver σ ε) : Nat → Head → σ → Result σ ε
  | 0,h,t => if (readRow p c h).enabled then .cutoff else perform d (finish p c h) t
  | fuel+1,h,t =>
    let row := readRow p c h
    if row.enabled then
      if row.checks then resume (perform d row.events t) (runRows p c d fuel row.next)
      else .assertion
    else perform d (finish p c h) t

theorem evaluated (p : Plan) (c : Config) (d : Driver σ ε) (fuel : Nat) (h : Head) :
    runRows p c d fuel h = emitted p c d fuel h := by
  induction fuel generalizing h with
  | zero => funext w; simp only [runRows,emitted,projection,model]
  | succ fuel ih => funext w; simp only [runRows,emitted,projection,model,ih]

def install (m : World) (v : Writeback) : World :=
  {m with regs := fun | .n => v.size | .d => v.dst | .s => v.src, flags := v.nzcv}

def initial (i : Input) (m : World) := install m (registers (prepare i))

theorem saved (i : Input) (m : World) :
    agree (initial i m) (issued i (prepare i).total) := ⟨rfl,rfl,rfl⟩

theorem prologueStores (i : Input) (m : World) (src : m.regs .s = i.src) :
    let flags := (registers (prepare i)).nzcv
    let ops := save (plan i) (issued i 0) ++ [.flags flags]
    ops.foldl execute m = initial i m := by
  have splitReg (u v : Reg → Addr) (hn : u .n = v .n) (hd : u .d = v .d)
      (hs : u .s = v .s) : u = v := funext fun r => by cases r <;> assumption
  by_cases cp : copy (plan i).kind = true
  · simp [save,cp,execute,initial,install,registers,issued]
    apply splitReg <;> rfl
  · have same : (prepare i).src = i.src := by
      change ¬copy i.kind = true at cp
      simp only [prepare,if_neg cp]
      split <;> split <;> rfl
    simp [save,cp,execute,initial,install,registers,issued]
    apply splitReg
    · rfl
    · rfl
    · exact src.trans same.symm

/-- The signed CPY direction is chosen by the sign of N. The unsigned
    branch uses the incoming N flag. -/
def fromRegs (i : Input) (m : World) : Plan :=
  let rev := if i.optionA then decide ((m.regs .n).toInt ≥ 0) else m.flags.getLsbD 3
  let back := decide (i.kind = .cpy) && rev
  ⟨i.kind, if i.optionA then (if back then .signedReverse else .signedForward)
    else (if back then .unsignedReverse else .unsignedForward)⟩

theorem forwardPositive (i : Input) (k : i.kind = .cpy) (f : forward i = true) :
    0 < (limit i).toNat := by
  apply Classical.byContradiction
  intro z
  have eq : limit i = 0 := BitVec.eq_of_toNat_eq (show (limit i).toNat = 0 by omega)
  simp [forward,k,eq,gt_iff_lt,BitVec.lt_def] at f
  omega

theorem control (i : Input) (m : World) : fromRegs i (initial i m) = plan i := by
  have nonneg := nonnegative i
  by_cases k : i.kind = .cpy
  · cases f : forward i
    · cases opt : i.optionA <;>
        simp [fromRegs,initial,install,registers,prepare,opt,f,plan,k,nonneg]
    · have pos := forwardPositive i k f
      cases opt : i.optionA <;>
        simp [fromRegs,initial,install,registers,prepare,opt,f,plan,k,negated,Nat.ne_of_gt pos]
  · have f : forward i = true := by simp [forward,k]
    cases opt : i.optionA <;> simp [fromRegs,initial,install,registers,prepare,opt,f,plan,k]

def head (m : World) : Head := ⟨m.regs .d,m.regs .s,m.regs .n,m.regs .n⟩

def issuedRun (i : Input) (err : Test) (fuel : Nat) (m : World) :=
  (generated i).map fun v =>
    let w := install m v
    runRows (fromRegs i w) ⟨false,i.src.setWidth 8,w.flags⟩ (drive err) fuel (head w) w

theorem refused (i : Input) (err : Test) (fuel : Nat) (m : World) :
    issuedRun i err fuel m = none ↔ ¬ Valid i := by
  simp [issuedRun,rejected]

theorem correspondence (i : Input) (ok : Valid i) (err : Test) (fuel : Nat) (m : World) :
    let w := initial i m
    issuedRun i err fuel m =
      some (IntegratedOutcome.main i (i.src.setWidth 8) w.flags err fuel w) := by
  rw [issuedRun,writeback i ok]
  change some (runRows (fromRegs i (initial i m)) _ _ _ _ _) = _
  rw [control,evaluated]
  rfl

theorem total (i : Input) (ok : Valid i) (err : Test) (fuel : Nat)
    (enough : rounds i ≤ fuel) (m : World) :
    (∃ u, issuedRun i err fuel m = some (.returned u)) ∨
    ∃ q u, issuedRun i err fuel m = some (.raised q u) := by
  simp only [correspondence i ok, Option.some.injEq]
  exact IntegratedOutcome.completeMain i ok _ _ _ _ enough _

theorem interrupted (i : Input) (ok : Valid i) (err : Test) (fuel : Nat)
    (enough : rounds i ≤ fuel) (m u : World) (q : Request) :
    let w := initial i m
    issuedRun i err fuel m = some (.raised q u) ↔
    ∃ before rest : List Request,
      (logical (plan i) ⟨false,i.src.setWidth 8,w.flags⟩ (rounds i) (start i)).1 =
          before ++ q::rest ∧
      perform (drive err) before w = .returned u ∧ before.foldl execute w = u ∧
      err q u = true := by
  simp only [correspondence i ok,Option.some.injEq]
  exact IntegratedOutcome.raised i ok _ _ _ _ enough _ _ _

#print axioms evaluated
#print axioms saved
#print axioms prologueStores
#print axioms forwardPositive
#print axioms control
#print axioms refused
#print axioms correspondence
#print axioms total
#print axioms interrupted
end NiuePay.IntegratedRun
