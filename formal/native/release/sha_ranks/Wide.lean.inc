import Lean
import ControlBounds
import CompressorSha512
set_option maxRecDepth 65536
set_option maxHeartbeats 0
@8@
@9@
def raw : Array Nat := #[@1@]
def env : Env := ⟨@0@⟩
def program : Array Op := #[@10@]
theorem decoded : (List.range raw.size).mapM (liftOne env @3@ @4@ raw) = some program.toList := by decide +kernel
theorem compressorIdentity : CompressorSha512.machineWords = [@2@] := by decide +kernel
def machine : Array Op := (((List.range raw.size).mapM (liftOne env @3@ @4@ raw)).getD []).toArray
theorem machineIsProgram : machine = program := by simp [machine,decoded]
def widths : List Nat := @7@
def le (xs : List Nat) : Nat := xs.foldr (fun b n => b+256*n) 0
theorem lookupTable : widthAddress @5@ raw[15]! raw[16]! = some @6@ ∧
    ([0,8,16].map (fun n => le ((widths.drop n).take 8))) = [48,64,28] := by decide +kernel
theorem sourceLoads : raw[11]! = 0xf9400434 ∧ raw[12]! = 0xb9400008 ∧ raw[17]! = 0xf8687928 ∧
    raw[22]! = 0x52800408 ∧ raw[43]! = 0xf9406676 ∧ raw[44]! = 0x92401ad7 := by decide +kernel
theorem liveWidths : preserved raw 12 161 20 [] ∧ preserved raw 45 56 23 [] ∧
    preserved raw 112 161 8 [158] ∧ preserved raw 119 146 10 [145] := by decide +kernel
def initial : State := ⟨0,0,0⟩
def expectedEnding (s : Bool) := if s then Exit.ret else Exit.stackFailure
def limit := @11@
def callerFuel := @12@
def caseLimit (c : Case) : Nat := if c.accepted then if c.pad == .early then @13@ else limit else @14@
theorem limit_bounds (c : Case) : caseLimit c ≤ limit := by
  unfold caseLimit; split <;> first | decide | (split <;> decide)
def Guaranteed (c : Case) : Prop := ∃ r, Runs program c initial r ∧ r.cost ≤ caseLimit c ∧
  r.ending = expectedEnding c.guardSame ∧ r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0)
@15@theorem allCases (c : Case) : Guaranteed c := by
  obtain ⟨tag,b,pad,stable⟩ := c
  have h : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases h tag with h|h|h|h <;> subst tag <;> cases b
  · exact t00 pad stable
  · exact t01 pad stable
  · exact t10 pad stable
  · exact t11 pad stable
  · exact t20 pad stable
  · exact t21 pad stable
  · exact t30 pad stable
  · exact t31 pad stable
theorem caseFinishes (tag : Fin 4) (capacity consumed : BitVec 64) (guardSame : Bool) :
    let c := classify tag capacity consumed guardSame
    ∃ r, Runs program c initial r ∧ r.cost ≤ caseLimit c ∧ r.ending = expectedEnding guardSame ∧
      r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0) :=
  allCases _
theorem finalizeFinishes (tag : Fin 4) (capacity consumed : BitVec 64) (guardSame : Bool) :
    let c := classify tag capacity consumed guardSame
    ∃ r, Runs program c initial r ∧ r.cost ≤ limit ∧ r.ending = expectedEnding guardSame ∧
      r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0) := by
  obtain ⟨r,run,bnd,ex,calls⟩ := caseFinishes tag capacity consumed guardSame
  exact ⟨r,run,Nat.le_trans bnd (limit_bounds _),ex,calls⟩
theorem nativeFinishes (tag : Fin 4) (capacity consumed : BitVec 64) (guardSame : Bool) :
    let c := classify tag capacity consumed guardSame
    ∃ r, Runs machine c initial r ∧ r.cost ≤ limit ∧ r.ending = expectedEnding guardSame ∧
      r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0) := by
  rw [machineIsProgram]
  exact finalizeFinishes tag capacity consumed guardSame
def mutantWords := raw.set! 146 1409286145
def mutant := program.set! 146 (.cond .groupsRemain 146 147)
theorem decodedMutation : (List.range mutantWords.size).mapM (liftOne env @3@ @4@ mutantWords) = some mutant.toList := by decide +kernel
def before (p : Array Op) (c : Case) : Nat → State → Option State
  | 0,s => some s | n+1,s => do
    let o ← p[s.pc]?; match step o c s with
    | .next t | .compressor t => before p c n t | .done _ => none
def outputStart (tag : Fin 4) : State :=
  let aligned := BitVec.ofNat 64 (digestWidth tag) &&& 0xfffffffffffffff8
  ⟨119,aligned,aligned⟩
def outputCount (c : Case) : Nat → State → Option (Nat × Nat × Nat)
  | 0,_ => none | n+1,s => do
    if s.pc = 162 then return (0,0,0)
    let o ← program[s.pc]?
    match step o c s with
    | .next t =>
      let (dt,groups,tail) ← outputCount c n t
      return (dt+1,groups+(if s.pc=119 then 1 else 0),tail+(if s.pc=152 then 1 else 0))
    | _ => none
theorem outputLoops (tag : Fin 4) (old8 old10 : BitVec 64) :
    let c : Case := ⟨tag,true,.early,true⟩
    let n := digestWidth tag
    before program c 17 ⟨102,old8,old10⟩ = some (outputStart tag) ∧
    outputCount c 256 (outputStart tag) = some (28*(n/8)+2+(if n%8=0 then 0 else 3+10*(n%8)),n/8,n%8) := by
  constructor
  · rfl
  · have h : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
    rcases h tag with h|h|h|h <;> subst tag <;> decide +kernel
def witness : Case := ⟨1,true,.early,true⟩
def stuckState : State := ⟨146,@16@,@17@⟩
theorem mutationReached : before mutant witness @18@ initial = some stuckState := by decide +kernel
theorem stuckWord : mutant[stuckState.pc]? = some (.cond .groupsRemain 146 147) := by decide +kernel
theorem stuckStep : step (.cond .groupsRemain 146 147) witness stuckState = .next stuckState := by decide +kernel
theorem mutationNeverReturns (gas : Nat) : walk mutant witness gas stuckState = none := by
  induction gas with | zero => rfl | succ n ih => simp [walk,stuckWord,stuckStep,ih]
open Lean in
run_cmd do
  for n in #[``nativeFinishes, ``finalizeFinishes, ``outputLoops, ``decoded, ``liveWidths, ``mutationNeverReturns] do
    for a in ← collectAxioms n do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "unexpected proof dependency {a} for {n}"
#print axioms nativeFinishes
#print axioms outputLoops
end Sha512FinalProgress
