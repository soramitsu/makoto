import SeededRetail
import HiddenClosure

/-! Transfer a checked million-row publication and its intermediate
ledgers to any initial state differing only in excluded model registers.
All observations and write coverage concern the original execution.
The restricted proof uses its PC sequence and the initial code image.
Decoder fidelity and coverage by the extracted graph remain premises. -/
namespace NiuePay.SeededSupport
open SegmentReplay (Addr Machine View run)
open SegmentRetail (Bytes offset duration point onStack onResult)
open HiddenState (Decoder Faithful Visits VaryOnly)
open HiddenSupport (Independent fetch selected)
open HiddenRegisters (sites)
open HiddenClosure (Effects)
open ContinuousRetail (Observed Trace Writes offsets)
open RetailColumns (Joined atStep enter leave frames)
open RetailSeed (million Loaded loaded)
open RetailResult (result)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- All four instruction bytes lie in the executable image, strictly
below the two mutable regions. The upper bound is exclusive. -/
theorem codeRange :
    sites.all (fun x => decide (0x100174000 ≤ x.1 ∧ x.1+4 ≤ 0x1001baa48)) = true :=
  by decide

/-- A single little-endian word check at each listed address in the
original entry memory. No later code bytes enter this condition. -/
def Image (entry : View) : Prop :=
  ∀ pc w, (pc,w) ∈ sites → fetch {entry with pc := BitVec.ofNat 64 pc} = some w

variable {S : Type} {m : Machine S} {d : Decoder S} {s a : S}
variable {states : Nat → S} {store : Nat → Addr → Prop} {fixed : Bytes} {ids : List Nat}

/-- Only the reference PC before each instruction is required.
The return PC is outside the fetched interval. -/
def PCs (m : Machine S) (states : Nat → S) : Prop :=
  ∀ i, i < 20069979 → (m.view (states i)).pc.toNat ∈ sites.map Prod.fst

private theorem unchanged {v orig : View}
    (stable : ∀ p : Addr, p.toNat < 0x30ffff000 → v.mem p = orig.mem p)
    {w : Nat} (site : (v.pc.toNat,w) ∈ sites) (img : Image orig) : fetch v = some w := by
  have bounds : 0x100174000 ≤ v.pc.toNat ∧ v.pc.toNat+4 ≤ 0x1001baa48 :=
    of_decide_eq_true (List.all_eq_true.mp codeRange _ site)
  have byte (i : Addr) (small : i.toNat ≤ 3) : v.mem (v.pc+i) = orig.mem (v.pc+i) := by
    apply stable
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  have initial := img _ _ site
  simp only [fetch,BitVec.ofNat_toNat,BitVec.setWidth_eq] at initial
  rw [fetch,stable v.pc (by omega),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]
  exact initial

theorem visits (trace : Trace m s states) (log : Writes m states store)
    (img : Image (m.view s)) (pcs : PCs m states) : Visits m s 20069979 selected := by
  intro i hi u reached
  have time : i ≤ offset 33 := by rw [offsets.2.2.1]; omega
  rw [← Option.some.inj ((ContinuousRetail.through trace time).symm.trans reached)]
  obtain ⟨⟨pc,w⟩,site,loc⟩ := List.mem_map.mp (pcs i hi)
  change pc = (m.view (states i)).pc.toNat at loc
  subst pc
  refine ⟨w,unchanged ?_ site img,site⟩
  intro p below
  exact ContinuousRetail.preserved trace log time p (by unfold onStack; omega)
    (.inr (by unfold onResult; omega))

private theorem within (i : Nat) : offset i ≤ offset 33 := by
  by_cases small : i ≤ 33
  · exact offsets.2.2.2 ⟨i,by omega⟩
  have stopped (k : Nat) : offset (33+k) = offset 33 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,ContinuousRetail.advance,ih,duration,List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by show SegmentRetailData.costs.length ≤ 33+k
                                  have count : SegmentRetailData.costs.length = 33 := by decide
                                  omega)]
      rfl
  exact Nat.le_of_eq (by rw [← stopped (i-33),show 33+(i-33) = i by omega])

private theorem times (k : Nat) : enter k ≤ offset 33 ∧ leave k ≤ offset 33 := by
  rw [leave,enter,← ContinuousRetail.advance]
  exact ⟨within _,within _⟩

/-- Hidden support transfers success and all visible data, without a
hypothesis that the machine's arbitrary admission test ignores hidden cells. -/
theorem reached (trace : Trace m s states)
    (ind : Independent m d s a 20069979 ids) {i : Nat} (hi : i ≤ offset 33) :
    run m i a = some (atStep m a i) ∧
    m.view (atStep m a i) = m.view (states i) ∧
    m.view (atStep m a i) = m.view (atStep m s i) := by
  have eq := ind.steps i (by rw [← offsets.2.2.1]; exact hi)
  have source := ContinuousRetail.through trace hi
  rw [source,Option.map_some] at eq
  cases alt : run m i a with
  | none => rw [alt] at eq; cases eq
  | some b =>
    rw [alt,Option.map_some] at eq
    simp only [atStep,alt,source,Option.getD_some]
    exact ⟨trivial,(Option.some.inj eq).symm,(Option.some.inj eq).symm⟩

theorem joined (trace : Trace m s states)
    (ind : Independent m d s a 20069979 ids) (same : m.view s = m.view a)
    (ref : Joined m s fixed million) : Joined m a fixed million := by
  have eq : frames m a = frames m s := by
    funext k
    rw [frames,frames,(reached trace ind (times k).1).2.2]
  refine ⟨?_,?_,?_,?_,?_,ref.source,?_⟩
  · rw [← same]
    exact ref.captures
  · intro k hk
    have before := reached trace ind (times k).1
    have after := reached trace ind (times k).2
    have ok := ref.visits k hk
    refine ⟨before.1,after.1,before.2.2.trans ok.before,after.2.2.trans ok.after,
      ?_,?_,?_,?_,?_⟩
    · rw [before.2.2]; exact ok.argument
    · rw [before.2.2]; exact ok.link
    · rw [after.2.2]; exact ok.sp
    · rw [after.2.2]; exact ok.count
    · rw [after.2.2]; exact ok.code
  · rw [eq]; exact ref.reads
  · rw [eq]; exact ref.initial
  · rw [RetailColumns.replay,eq]; exact ref.driver
  · rw [(reached trace ind (times 15).2).2.2]
    exact ref.finalLedger

/-- Assertions on the alternate entry. Independent also gives equality
of decoded accesses, and preservation of every excluded register in each
run at every prefix. Completion includes the exact source bytes. -/
structure Result (m : Machine S) (d : Decoder S) (s a : S) (fixed : Bytes)
    (ids : List Nat) : Prop where
  independent : Independent m d s a 20069979 ids
  start : (m.view a).pc = 0x100177628
  steps : ∀ i, i ≤ 20069979 → run m i a = some (atStep m a i)
  checkpoints : ∀ j, j ≤ 33 → m.view (atStep m a (offset j)) = point fixed j
  inputs : ∀ i, i ≤ 20069979 → Loaded (m.view (atStep m a i)).mem
  preserved : ∀ i, i ≤ 20069979 → ∀ p, ¬onStack p → ¬onResult p →
    (m.view (atStep m a i)).mem p = (m.view a).mem p
  unpublished : ∀ i, i ≤ 20069945 → ∀ p, onResult p →
    (m.view (atStep m a i)).mem p = (m.view a).mem p
  calls : Joined m a fixed million
  ledgers : ∀ k, k < 16 → ∃ xs ys rest,
    BlockedChain.partition million = xs ++ ys :: rest ∧ xs.length = k ∧
      RetailPrefixes.Agrees m a xs ys
  completion : ∃ b, run m 20069979 a = some b ∧ m.view b = point fixed 33 ∧
    (m.view b).pc = 0x340000000 ∧ (m.view b).sp = 0x30ffff5b0 ∧
    ∀ p, onResult p → (m.view b).mem p = some (RetailResult.byteAt
      (BlockedChain.publish (result million).outcome.totals) (p.toNat-0x330000fa0))

theorem transfer (img : Loaded (m.view s).mem) (entry : m.view s = point fixed 0)
    (trace : Trace m s states) (log : Writes m states store) (seen : Observed m states fixed)
    (same : m.view s = m.view a) (ind : Independent m d s a 20069979 ids) :
    Result m d s a fixed ids := by
  obtain ⟨ref,_,pc,b,ok,_,final,stop,sp,pub,_⟩ := SeededRetail.actual img entry trace log seen
  have calls := joined trace ind same ref
  have inRange (i : Nat) (hi : i ≤ 20069979) : i ≤ offset 33 := by
    rw [offsets.2.2.1]
    exact hi
  refine ⟨ind,?_,fun i hi => (reached trace ind (inRange i hi)).1,?_,?_,?_,?_,calls,
    RetailPrefixes.every SeededRetail.certified.size SeededRetail.certified.prefixes calls,?_⟩
  · rw [← same]; exact pc
  · intro j hj
    rw [(reached trace ind (within j)).2.1]
    exact ContinuousRetail.checkpoint trace log entry seen hj
  · intro i hi
    rw [(reached trace ind (inRange i hi)).2.1]
    exact loaded.mpr (ContinuousRetail.inputs trace log (loaded.mp img) (inRange i hi))
  · intro i hi p off outside
    rw [(reached trace ind (inRange i hi)).2.1,← same]
    exact ContinuousRetail.preserved trace log (inRange i hi) p off (.inr outside)
  · intro i hi p hit
    rw [(reached trace ind (inRange i (by omega))).2.1,← same]
    exact ContinuousRetail.unpublished trace log hi p hit
  · have last := reached trace ind (inRange 20069979 (Nat.le_refl _))
    have done := last.2.2
    have endpoint : atStep m s 20069979 = b := by rw [atStep,ok,Option.getD_some]
    rw [endpoint] at done
    exact ⟨_,last.1,done.trans final,by rw [done]; exact stop,by rw [done]; exact sp,
      by rw [done]; exact pub⟩

/-- Address each of the 96 source bytes by its position in the result. -/
theorem publication (ok : Result m d s a fixed ids) (i : Fin 96) :
    (m.view (atStep m a 20069979)).mem (BitVec.ofNat 64 (0x330000fa0+i.val)) =
    some (RetailResult.byteAt (BlockedChain.publish (result million).outcome.totals) i.val) := by
  obtain ⟨b,hit,_,_,_,bytes⟩ := ok.completion
  have addr : (BitVec.ofNat 64 (0x330000fa0+i.val)).toNat = 0x330000fa0+i.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have inside : onResult (BitVec.ofNat 64 (0x330000fa0+i.val)) := by
    unfold onResult
    omega
  rw [atStep,hit,Option.getD_some,bytes _ inside,addr,Nat.add_sub_cancel_left]

/-- The full graph permits arbitrary changes to the 38 omitted register
symbols, without any code-image or dispatch selection condition. -/
theorem unfiltered (faithful : Faithful m d) (effects : Effects d true (fun _ => True))
    (img : Loaded (m.view s).mem) (entry : m.view s = point fixed 0)
    (trace : Trace m s states) (log : Writes m states store) (seen : Observed m states fixed)
    (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excludedAll (d.cells s) (d.cells a)) :
    Result m d s a fixed HiddenRegisters.excludedAll :=
  transfer img entry trace log seen same
    (HiddenClosure.unfiltered faithful effects same change 20069979)

/-- The restricted graph permits arbitrary changes to 861 omitted
register symbols. Both fetch conditions follow from the original
execution, even when the alternate hidden contents differ. -/
theorem restricted (faithful : Faithful m d) (effects : Effects d false selected)
    (img : Loaded (m.view s).mem) (entry : m.view s = point fixed 0)
    (trace : Trace m s states) (log : Writes m states store) (seen : Observed m states fixed)
    (code : Image (m.view s)) (pcs : PCs m states) (same : m.view s = m.view a)
    (change : VaryOnly HiddenRegisters.excluded (d.cells s) (d.cells a)) :
    Result m d s a fixed HiddenRegisters.excluded ∧
      Visits m s 20069979 selected ∧ Visits m a 20069979 selected := by
  have path := visits trace log code pcs
  have alt := HiddenClosure.restricted faithful effects path same change
  exact ⟨transfer img entry trace log seen same alt.1,path,alt.2⟩

#print axioms codeRange
#print axioms visits
#print axioms reached
#print axioms joined
#print axioms transfer
#print axioms publication
#print axioms unfiltered
#print axioms restricted
end NiuePay.SeededSupport
