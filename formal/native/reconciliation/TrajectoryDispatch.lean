import SailPath
import SailDataProcImm
import SailDataProcReg
import SailDataProcFPSIMD
import SailLoadStore

/-! Losslessness of the projected decode boundary on all reached sites.
The tag and positional arguments suffice to recover the original word.
For nonbranches the resulting word is still interpreted by RetailDecode.
No correctness assertion about the generated C runtime is used here. -/
namespace NiuePay.Trajectory.Dispatch
open SailFields
open HiddenRegisters (sites)
open RetailDecode (Registers Memory Effect)
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

inductive Group where
  | immediate | branch | memory | reg | simd
  deriving DecidableEq

def classify (w : Nat) : Option Group :=
  let x := (w >>> 25) % 16
  if x == 8 || x == 9 then some .immediate
  else if x == 10 || x == 11 then some .branch
  else if x == 4 || x == 6 || x == 12 || x == 14 then some .memory
  else if x == 5 || x == 13 then some .reg
  else if x == 7 || x == 15 then some .simd
  else none

def declarations : Group → List Clause
  | .immediate => SailDataProcImm.source
  | .branch => SailBranchExcSys.source
  | .memory => SailLoadStore.source
  | .reg => SailDataProcReg.source
  | .simd => SailDataProcFPSIMD.source

def compiled : Group → List Clause
  | .immediate => SailDataProcImm.compiled
  | .branch => SailBranchExcSys.compiled
  | .memory => SailLoadStore.compiled
  | .reg => SailDataProcReg.compiled
  | .simd => SailDataProcFPSIMD.compiled

def sourceCall (g : Group) (w : Nat) :=
  dispatch slice (declarations g) w 0 (fun _ => true)

def cCall (g : Group) (w : Nat) :=
  dispatch extract (compiled g) w 0 (fun _ => true)

theorem same (g : Group) (w : Nat) : cCall g w = sourceCall g w := by
  unfold cCall sourceCall
  cases g <;> simp only [compiled, declarations]
  · exact SailDataProcImm.arguments w 0 (fun _ => true)
  · exact SailBranchExcSys.arguments w 0 (fun _ => true)
  · exact SailLoadStore.arguments w 0 (fun _ => true)
  · exact SailDataProcReg.arguments w 0 (fun _ => true)
  · exact SailDataProcFPSIMD.arguments w 0 (fun _ => true)

def encode (g : Group) (call : Call) : Option Nat := do
  let spec ← (declarations g).find? fun c => c.tag == call.1
  guard (spec.fields.length = call.2.length)
  return (spec.fields.zip call.2).foldl (fun w x => w ||| (x.2 <<< x.1.1)) spec.value

def recover (decode : Group → Nat → Option Call) (w : Nat) := do
  let g ← classify w
  let operands ← decode g w
  encode g operands

def accepts (s : Nat × Nat) := recover sourceCall s.2 == some s.2

theorem lossless : sites.all accepts = true := by decide +kernel

theorem recoverable {pc w : Nat} (site : (pc,w) ∈ sites) :
    recover sourceCall w = some w ∧ recover cCall w = some w := by
  have a := List.all_eq_true.mp lossless (pc,w) site
  simp only [accepts,beq_iff_eq] at a
  have eq : cCall = sourceCall := funext fun g => funext (same g)
  rw [eq]
  exact ⟨a,a⟩

theorem loaded {pc : Nat} (ok : SailPath.located pc = true) :
    (pc,RetailTrace.word RetailTraceData.pages pc) ∈ sites := by
  obtain ⟨⟨addr,w⟩,hit,rfl⟩ := List.mem_map.mp ((SailPath.location pc).mp ok)
  have eq : RetailTrace.word RetailTraceData.pages addr = w :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp RetailFetch.words _ hit)).2
  exact eq.symm ▸ hit

inductive Origin where
  | sail | generated

def decode (origin : Origin) (r : Registers) (m : Memory) (pc w : Nat) : Option Effect :=
  if SailControl.isBranch w then
    let plan := match origin with
      | .sail => SailControl.fromSource pc w
      | .generated => SailControl.fromC pc w
    plan.bind (SailControl.effect r pc)
  else
    let read := match origin with
      | .sail => sourceCall
      | .generated => cCall
    (recover read w).bind (RetailDecode.execute r m pc)

theorem faithful (origin : Origin) (r : Registers) (m : Memory) {pc w : Nat}
    (site : (pc,w) ∈ sites) : decode origin r m pc w = RetailDecode.execute r m pc w := by
  unfold decode
  split
  · rename_i branch
    cases origin
    · exact (SailSites.branch site branch r m).1.symm
    · exact (SailSites.branch site branch r m).2.symm
  obtain ⟨a,b⟩ := recoverable site
  cases origin with
  | sail =>
    change (recover sourceCall w).bind (RetailDecode.execute r m pc) = _
    rw [a]
    rfl
  | generated =>
    change (recover cCall w).bind (RetailDecode.execute r m pc) = _
    rw [b]
    rfl

#print axioms same
#print axioms lossless
#print axioms recoverable
#print axioms loaded
#print axioms faithful
end NiuePay.Trajectory.Dispatch
