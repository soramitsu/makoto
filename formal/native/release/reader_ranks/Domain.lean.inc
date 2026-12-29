import ControlBounds
import ScalarProgress
import ReaderDomains
import Utf8Complete
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option linter.unusedVariables false
@0@
@1@
def env : Env := ⟨@2@⟩
@3@private def modeSites : List Nat := @4@
def utfSite := @5@
def accepted (site : Nat) : Bool := site == utfSite || modeSites.contains site
def target (site : Nat) : Nat := if site = utfSite then @6@ else @7@
def Typed (site : Nat) (w : Witness) : Prop := site ≠ utfSite → canonical w.mode = true
def limit (site : Nat) (w : Witness) : Nat := if site = utfSite then 88*(w.last.toNat-w.first.toNat)+404 else 142
def uniformLimit (site : Nat) : Nat := if site = utfSite then 88*(2^64-1)+404 else 142
theorem limit_le_uniform (site : Nat) (w : Witness) : limit site w ≤ uniformLimit site := by
  have hl := w.last.isLt
  unfold limit uniformLimit; split <;> omega
open Norito.Release.Utf8Progress
def Leaf (site : Nat) (w : Witness) (steps : Nat) : Prop := accepted site = true ∧
  if site = utfSite then ∃ pc dt ret, entry w.first.toNat w.last.toNat w.size.toNat = some pc ∧
    Run decodedTable nativeCost 84 w.choices w.clobbers w.scalarChoices pc (entryCount w.first.toNat w.last.toNat w.size.toNat) dt ret ∧ steps = 19+dt
  else (prefixPaths w).has steps
theorem leafFinishes (site : Nat) (w : Witness) (hsite : accepted site = true) (h : Typed site w) :
    ∃ steps, Leaf site w steps ∧ steps ≤ limit site w := by
  by_cases isUtf : site = utfSite
  · obtain ⟨pc,dt,ret,ent,run,bound⟩ := validatorTerminates _ _ _ ⟨w.first.isLt,w.last.isLt,w.size.isLt⟩ w.choices w.clobbers w.scalarChoices
    exact ⟨19+dt, ⟨hsite,by simpa only [if_pos isUtf] using (show ∃ q t r, entry w.first.toNat w.last.toNat w.size.toNat = some q ∧ Run decodedTable nativeCost 84 w.choices w.clobbers w.scalarChoices q (entryCount w.first.toNat w.last.toNat w.size.toNat) t r ∧ 19+dt = 19+t from ⟨pc,dt,ret,ent,run,rfl⟩)⟩,by simpa only [limit,if_pos isUtf] using bound⟩
  · obtain ⟨steps,path,bound⟩ := prefixFinishes w (h isUtf)
    exact ⟨steps,⟨hsite,by simpa only [if_neg isUtf] using path⟩,by simpa only [limit,if_neg isUtf] using bound⟩
def LiveMode (site : Nat) (w : Witness) : Prop := match site with
@8@  | @5@ => True
  | _ => False
theorem modeTyped (site : Nat) (w : Witness) (live : LiveMode site w) : Typed site w := by
  unfold LiveMode at live; split at live
@9@  · simp_all [Typed,utfSite]
  · contradiction
theorem utfReaderExtent (ok : Bool) (pos next count stop size final : Nat)
    (post : ok = true → PrefixPost pos next stop size)
    (acceptedGuard : (if ok then handoff next count stop else none) = some final) :
    next ≤ final ∧ final ≤ stop ∧ final ≤ size ∧ final < 2^64 := by
  obtain ⟨decoded,granted⟩ := site@10@_bounded ok pos next count stop size post
  exact granted final (decoded.trans (congrArg some acceptedGuard))
def callerBody : Nat → Option Body
@11@  | _ => none
def decodedTarget (site : Nat) : Option Nat := do
  let body ← callerBody site
  let w ← body.words.lookup site
  guard (w >>> 26 == 37 || w >>> 26 == 5)
  Norito.Native.Flow.target site (w % 2^26) 26
theorem allLinked : (utfSite :: modeSites).all (fun pc => decodedTarget pc == some (target pc)) = true := by decide +kernel
theorem linked {site : Nat} (h : accepted site = true) : decodedTarget site = some (target site) := by
  have mem : site ∈ utfSite :: modeSites := by simpa [accepted, List.contains_iff_mem] using h
  exact eq_of_beq (List.all_eq_true.mp allLinked site mem)
def mutatedBody : Body := { body@12@ with words := body@12@.words.map (fun (p,w) => (p,if p = @14@ then @15@ else w)) }
theorem nonBooleanModeRejected : valid env mutatedBody = false ∧ canonical 2 = false := by decide +kernel
theorem fixtureModeMutationReachable : ((List.range 17).all fun i =>
    let pc := @13@+4*i
    ((mutatedBody.words.lookup pc).bind (nexts env mutatedBody.start mutatedBody.finish pc)) == some [pc+4]) = true ∧
    mutatedBody.words.lookup @14@ = some @15@ ∧ effect @15@ 3 = .value 2 := by decide +kernel
@16@
run_cmd checkCoreAxioms ``entryFinishes true
open Lean in
run_cmd do
  let existing ← collectAxioms ``entryFinishes
  for name in #[``modeTyped, ``leafFinishes, ``linked, ``fixtureModeMutationReachable, ``utfReaderExtent] do
    for a in ← collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a || (name == ``leafFinishes && existing.contains a) do
        throwError "unexpected proof dependency {a} for {name}"
#print axioms modeTyped
#print axioms leafFinishes
#print axioms linked
end Norito.Release.AcyclicDomains
