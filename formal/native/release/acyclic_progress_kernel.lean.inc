namespace Norito.Release.Acyclic
open Norito.Release.Bounds Norito.Release.AcyclicDomains

-- The CBZ W3 instruction at entry reads the caller's actual mode bits.
-- Each compact LDRB post-increments the input byte pointer at the same time
-- that each completed continuation advances the shift index for its next load.
def prefixBranch (w : Witness) (s : Nat) :=
  if s / 256 = PrefixControl.base+8 then w.mode.setWidth 32 != 0 else w.choices (s/256) ((s%256)/4)

def prefixByte (w : Witness) (s : Nat) := w.bytes (w.first + BitVec.ofNat 64 ((s%256)/4))

theorem compactLoadAddress (w : Witness) (i : Fin 10) (cls : Fin 3) :
    prefixByte w (PrefixControl.key (PrefixControl.base+52) i.val cls.val) = w.bytes (w.first + BitVec.ofNat 64 i.val) := by
  have shift : (PrefixControl.key (PrefixControl.base+52) i.val cls.val % 256) / 4 = i.val := by
    unfold PrefixControl.key PrefixControl.base
    have := i.isLt
    have := cls.isLt
    omega
  simp only [prefixByte,shift]

theorem nativeModeBranch (w : Witness) :
    PrefixControl.program PrefixControl.raw PrefixControl.base (PrefixControl.key (PrefixControl.base+8) 0 0) =
      some (.choose 1 (PrefixControl.key (PrefixControl.base+12) 0 0) (PrefixControl.key (PrefixControl.base+108) 0 0)) ∧
    prefixBranch w (PrefixControl.key (PrefixControl.base+8) 0 0) = (w.mode.setWidth 32 != 0) := by
  constructor
  · decide +kernel
  · rfl

def kernelLeaf (args : Arguments) (h : List Nat) (p dst n : Nat) : Prop :=
  let w := args h p
  target (contractSite p) = dst ∧
    if contractSite p = utfSite then
      ∃ q dt ret, Utf8Progress.entry w.first.toNat w.last.toNat w.size.toNat = some q ∧
        Utf8Progress.Run Utf8Progress.decodedTable Utf8Progress.nativeCost 84 w.choices w.clobbers w.scalarChoices q
          (Utf8Progress.entryCount w.first.toNat w.last.toNat w.size.toNat) dt ret ∧ n = 19+dt
    else PrefixControl.Run (PrefixControl.program PrefixControl.raw PrefixControl.base) (prefixBranch w) (prefixByte w)
      (PrefixControl.key PrefixControl.base 0 0) n

theorem allKernelReturns (args : Arguments) (pick : List Nat → Nat → Bool) {pc cap} (within : (pc,cap) ∈ entryBounds) :
    ∃ n, Returns linked pick (kernelLeaf args) [] pc n ∧ n ≤ cap := by
  have info := List.all_eq_true.mp entryCosts _ within
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at info
  have leafTotal (h : List Nat) (p dst budget : Nat) (site : lookupLimit p dst = some budget) :
      ∃ n, kernelLeaf args h p dst n ∧ n ≤ budget := by
    obtain ⟨_,dest,cap⟩ := matched site
    let w := args h p
    by_cases utf : contractSite p = utfSite
    · have bounded := limit_le_uniform (contractSite p) w
      simp only [uniformLimit,if_pos utf] at cap bounded
      simp only [limit,if_pos utf] at bounded
      obtain ⟨q,dt,e,started,done,n⟩ := Utf8Progress.validatorTerminates w.first.toNat w.last.toNat w.size.toNat
        ⟨w.first.isLt,w.last.isLt,w.size.isLt⟩ w.choices w.clobbers w.scalarChoices
      exact ⟨19+dt,⟨dest,by simpa only [if_pos utf] using
        (show ∃ q dt' ret, Utf8Progress.entry w.first.toNat w.last.toNat w.size.toNat = some q ∧
          Utf8Progress.Run Utf8Progress.decodedTable Utf8Progress.nativeCost 84 w.choices w.clobbers w.scalarChoices q
            (Utf8Progress.entryCount w.first.toNat w.last.toNat w.size.toNat) dt' ret ∧ 19+dt = 19+dt' from ⟨q,dt,e,started,done,rfl⟩)⟩,by omega⟩
    · obtain ⟨dt,done,bound⟩ := PrefixControl.prefixReturns (prefixBranch w) (prefixByte w)
      simp only [uniformLimit,if_neg utf] at cap
      exact ⟨dt,⟨dest,by simpa only [if_neg utf] using done⟩,by omega⟩
  simpa only [← info.2,linked] using composed ranked pick (kernelLeaf args) leafTotal [] pc (info.2 ▸ info.1)

-- In a reached prefix call this is the actual W3 before the native CBZ. The
-- native return proof also covers noncanonical values, so it needs no new
-- call-site assumption and no argument normalization.
theorem reachedPrefixMode (p : Nat) (w : Witness) (reach : LiveMode p w) (isPrefix : p ≠ utfSite) :
    canonical w.mode = true ∧
    prefixBranch w (PrefixControl.key (PrefixControl.base+8) 0 0) = (w.mode.setWidth 32 != 0) :=
  ⟨modeTyped p w reach isPrefix,(nativeModeBranch w).2⟩
end Norito.Release.Acyclic
open Lean in
run_cmd do
  for name in [``Norito.Release.Acyclic.allKernelReturns, ``Norito.Release.Acyclic.reachedPrefixMode] do
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains axiomName do
        throwError "unexpected dependency {axiomName} of {name}"
#print axioms Norito.Release.Acyclic.allKernelReturns
#print axioms Norito.Release.Acyclic.reachedPrefixMode
