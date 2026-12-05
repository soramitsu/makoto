import audit.NativeProof.MixedSourceGoal
import audit.NativeProof.EvidenceWire

namespace NativeProof.MixedReceipt

open DirectAffineGoal EvidenceReplay HostMatrixSource

/-- Pack the signed prefix used by the host, checking that the i128 conversion
preserves each integer. The first coefficient is the constant. -/
private def packRow (r : Row) (i : Nat) : Nat → Option (List Coeff)
  | 0 => some []
  | n+1 => do
    let x := BitVec.ofInt 128 (r i)
    guard (x.toInt = r i)
    let rest ← packRow r (i+1) n
    return x :: rest

private def branch (width : Nat) (rs : List Row) := rs.mapM (fun r => packRow r 0 (width+1))

def pack (width : Nat) (rows : Branches) : Option (List Matrix) := rows.mapM (branch width)

/-- Invoke the audited checker on the actual two vectors returned by the
source-lifted Rust host. Host rejection, resource errors and Core exhaustion
all prevent a true verdict. -/
def invoke (k : Kernel) (fuel : Nat) (m : Matrix) (ws : Weights) : Bool :=
  match build m ws with
  | .invoke data chosen cols =>
    decide (CoreExec.observe k.program fuel k.entryId [.words data,.words chosen,.word cols] none =
      some (.flag true,none))
  | _ => false

private def ordered (k : Kernel) (fuel : Nat) (ms : List Matrix) (weights : List Weights) : Bool :=
  !ms.isEmpty && ms.length == weights.length &&
  weights.all (fun ws => ws.all (fun w => w.toNat < 2^63)) &&
  (ms.zip weights).all (fun (m,ws) => invoke k fuel m ws)

/-- Check the supplied witnesses in branch and row order, including the
weights of rows the host later skips. -/
def check (k : Kernel) (kernelFuel width : Nat) (rows : Branches) (weights : List Weights) : Bool :=
  match pack width rows with
  | none => false
  | some ms => ordered k kernelFuel ms weights

private theorem packed_row (r : Row) (i n : Nat) (xs : List Coeff)
    (ok : packRow r i n = some xs) :
    xs.length = n ∧ xs.flatMap fields = MatrixTransport.encodeRow r i n := by
  induction n generalizing i xs with
  | zero => cases ok; exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [packRow,bind,Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨_,fits,ys,tail,rfl⟩ := ok
    have word : (BitVec.ofInt 128 (r i)).toInt = r i := by simpa [guard] using fits
    obtain ⟨len,encoded⟩ := ih (i+1) ys tail
    exact ⟨by simp [len],by simp [MatrixTransport.encodeRow,HostMatrix.encoded_coefficient,word,encoded]⟩

private theorem accumulated (r : List Coeff) (xs : List Nat) :
    r.foldl (fun a x => a ++ fields x) xs = xs ++ r.flatMap fields := by
  induction r generalizing xs with
  | nil => simp
  | cons x r ih => simp [ih,List.append_assoc]

private theorem packed_branch (w : Nat) (b : List Row) (m : Matrix)
    (ok : branch w b = some m) :
    (∀ r ∈ m, r.length = w+1) ∧
    ∀ (ws : Weights) (cs selected : List Nat),
      let ps := MatrixTransport.picked ((ws.map BitVec.toNat).zip b)
      emit (m.zip ws) cs selected =
        (cs ++ MatrixTransport.flatten (w+1) ps,selected ++ ps.map Prod.fst) := by
  induction b generalizing m with
  | nil => cases ok; exact ⟨by simp,by simp [emit,MatrixTransport.picked,MatrixTransport.flatten]⟩
  | cons r b ih =>
    simp only [branch,List.mapM_cons,bind,Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨x,head,more,tail,rfl⟩ := ok
    obtain ⟨len,data⟩ := packed_row r 0 (w+1) x head
    obtain ⟨rect,rest⟩ := ih more tail
    refine ⟨by simpa using And.intro len rect,?_⟩
    intro ws cs selected
    cases ws with
    | nil => simp [emit,MatrixTransport.picked,MatrixTransport.flatten]
    | cons a ws =>
      by_cases zero : a.toNat = 0
      · simpa [emit,MatrixTransport.picked,zero] using rest ws cs selected
      · simpa [emit,MatrixTransport.picked,MatrixTransport.flatten,zero,accumulated,← List.flatMap_def,data,List.append_assoc]
          using rest ws (cs ++ x.flatMap fields) (selected ++ [a.toNat])

private theorem call_args (k : Kernel) (f w : Nat) (b : List Row) (m : Matrix) (ws : Weights)
    (packed : branch w b = some m) (ok : invoke k f m ws = true) :
    ∃ input : MatrixWire.Input, MatrixWire.columns input = w+1 ∧
      MatrixWire.multipliers input = (MatrixTransport.picked ((ws.map BitVec.toNat).zip b)).map Prod.fst ∧
      MatrixWire.cells input = MatrixTransport.flatten (MatrixWire.columns input)
        (MatrixTransport.picked ((ws.map BitVec.toNat).zip b)) ∧
      CoreExec.observe k.program f k.entryId [.words (MatrixWire.cells input),
        .words (MatrixWire.multipliers input),.word (MatrixWire.columns input)] none = some (.flag true,none) := by
  cases call : build m ws with
  | reject => simp [invoke,call] at ok
  | limit => simp [invoke,call] at ok
  | invoke data chosen cols =>
    have observed := of_decide_eq_true (by simpa only [invoke,call] using ok)
    have nonempty : chosen ≠ [] := by
      intro empty
      subst chosen
      have longer := CoreExec.extend_observe k.program f 160 k.entryId _ _ _ observed
      have rejected : CoreExec.observe k.program (f+160) k.entryId [.words data,.words [],.word cols] none =
          some (.flag false,none) := by unfold CoreExec.observe; rw [k.entry]; cbv
      rw [rejected] at longer
      contradiction
    obtain ⟨input,cells,weights,columns⟩ := HostMatrix.as_input m ws call nonempty
    obtain ⟨rect,emits⟩ := packed_branch w b m packed
    have sent := emits ws [] []
    simp only [List.nil_append] at sent
    cases m with
    | nil => cases call
    | cons r rs =>
      have width := rect r (by simp)
      simp only [build] at call
      split at call
      · contradiction
      split at call
      · contradiction
      rw [sent] at call
      cases call
      exact ⟨input,columns.trans width,weights,by simpa only [columns,width] using cells,
        by simpa only [cells,weights,columns] using observed⟩

private theorem bridge (k : Kernel) (f w : Nat) (rows : Branches) (ms : List Matrix)
    (weights : List Weights) (packed : pack w rows = some ms)
    (count : ms.length = weights.length)
    (every : ∀ m ws, (m,ws) ∈ ms.zip weights → invoke k f m ws = true) :
    DirectAffineGoal.Accepted k w rows := by
  induction rows generalizing ms weights with
  | nil => intro b h; cases h
  | cons b bs ih =>
    simp only [pack,List.mapM_cons,bind,Option.bind_eq_some_iff, pure, Option.some.injEq] at packed
    obtain ⟨m,hm,ms,tail,rfl⟩ := packed
    cases weights with
    | nil => simp at count
    | cons ws wss =>
      have first := every m ws (by simp)
      have others := ih ms wss tail (by simpa using count)
        (fun m ws h => every m ws (List.mem_cons_of_mem _ h))
      intro x hx
      rcases List.mem_cons.mp hx with rfl | later
      · obtain ⟨input,cols,selected,cells,observed⟩ := call_args k f w x m ws hm first
        exact ⟨input,ws.map BitVec.toNat,f,cols,selected,cells,observed⟩
      · exact others x later

theorem accepted (k : Kernel) (f w : Nat) (rows : Branches) (weights : List Weights)
    (ok : check k f w rows weights = true) : DirectAffineGoal.Accepted k w rows := by
  cases packed : pack w rows with
  | none => simp [check,packed] at ok
  | some ms =>
    simp [check,packed,ordered] at ok
    exact bridge k f w rows ms weights packed ok.1.1.2 (fun m ws h => ok.2 m ws h)

theorem checked_source (ds : List MixedDeclarations.Decl) (claim : RawGround.Raw) (ps : List RawGround.Raw)
    (depth : Nat) (cuts : Scheduler.Cuts) (hints : Scheduler.Hints) (fuel w : Nat) (rows : Branches)
    (ran : MixedGoal.prepareSource ds claim ps depth cuts hints fuel = some (w,rows))
    (k : Kernel) (kernelFuel : Nat) (weights : List Weights) (ok : check k kernelFuel w rows weights = true)
    (rho : Nat → BinderRead.Source α) (typed : MixedDeclarations.Typed ds rho)
    (holds : ∀ p ∈ ps, DirectFormula.original depth p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    DirectFormula.original depth claim (MixedGoal.sourceEnv ds rho) = some (.p true) :=
  MixedGoal.checked_source ds claim ps depth cuts hints fuel w rows ran k (accepted k _ _ _ _ ok) rho typed holds


private abbrev Prepared := Option (Nat × Branches)

/-- Only the direct selector uses this mixed-source translation. The verifier
supplies the independently regenerated source terms, schedule and identity. -/
private def direct : Regenerate Prepared where
  tree := fun _ _ _ => none
  pruned := fun _ _ => none
  components := fun _ _ => none
  leaf := fun sel prepared => do
    guard (sel = .direct)
    let (w,rs) ← prepared
    pack w rs

private theorem regenerated (g : Prepared) (c : Cert) (ms : List Matrix)
    (ok : regen direct g c = some ms) :
    c.translation = .direct ∧ ∃ w rs, g = some (w,rs) ∧ pack w rs = some ms := by
  cases route : EvidenceSource.kind c.translation <;>
    simp only [regen,route,direct,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  case tree => obtain ⟨_,_,_,_,_,_,bad⟩ := ok; cases bad
  case pruned => obtain ⟨_,_,_,_,_,_,bad⟩ := ok; cases bad
  case components => obtain ⟨_,_,_,_,_,bad,_⟩ := ok; cases bad
  case leaf =>
    obtain ⟨_,_,_,_,_,_,_,sel,⟨w,rs⟩,hg,hp⟩ := ok
    exact ⟨by simpa [guard] using sel,w,rs,hg,hp⟩

def replayPrepared (prepared : Option (Nat × Branches)) (k : Kernel) (kernelFuel : Nat)
    (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes) :=
  EvidenceReplay.accept read EvidenceWire.canonical direct (invoke k kernelFuel) expected prepared bytes

/-- The decoded witness arrays, in their original order, pass on precisely
the matrices regenerated from the supplied declarations and raw terms.
Canonical re-encoding binds the result for any supplied decoder. -/
theorem prepared_contents (prepared : Option (Nat × Branches)) (k : Kernel) (kernelFuel : Nat)
    (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes)
    (ok : replayPrepared prepared k kernelFuel read expected bytes = some ()) :
    ∃ c w rows, read bytes = some c ∧ c.toExpected = expected ∧ bytes = EvidenceWire.render c ∧
      c.translation = .direct ∧ prepared = some (w,rows) ∧ check k kernelFuel w rows c.weights = true := by
  obtain ⟨c,ms,h,canonical,range⟩ := EvidenceWire.serialized read direct (invoke k kernelFuel) expected _ bytes ok
  obtain ⟨selector,w,rows,ran,packed⟩ := regenerated _ _ ms h.regenerated
  refine ⟨c,w,rows,h.decoded,h.identity,canonical,selector,ran,?_⟩
  simpa [check,packed,ordered] using And.intro (And.intro (And.intro h.nonempty h.count) range) h.every

def replaySource (ds : List MixedDeclarations.Decl) (claim : RawGround.Raw) (ps : List RawGround.Raw)
    (depth : Nat) (hints : Scheduler.Hints) (fuel : Nat) (k : Kernel) (kernelFuel : Nat)
    (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes) :=
  replayPrepared (MixedGoal.prepareSource ds claim ps depth .disabled hints fuel) k kernelFuel read expected bytes

theorem contents (ds : List MixedDeclarations.Decl) (claim : RawGround.Raw) (ps : List RawGround.Raw)
    (depth : Nat) (hints : Scheduler.Hints) (fuel : Nat) (k : Kernel) (kernelFuel : Nat)
    (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes)
    (ok : replaySource ds claim ps depth hints fuel k kernelFuel read expected bytes = some ()) :
    ∃ c w rows, read bytes = some c ∧ c.toExpected = expected ∧ bytes = EvidenceWire.render c ∧
      c.translation = .direct ∧ MixedGoal.prepareSource ds claim ps depth .disabled hints fuel = some (w,rows) ∧
      check k kernelFuel w rows c.weights = true :=
  prepared_contents _ k kernelFuel read expected bytes ok

theorem checked_bytes (ds : List MixedDeclarations.Decl) (claim : RawGround.Raw) (ps : List RawGround.Raw)
    (depth : Nat) (hints : Scheduler.Hints) (fuel : Nat) (k : Kernel) (kernelFuel : Nat)
    (read : Bytes → Option Cert) (expected : Expected) (bytes : Bytes)
    (ok : replaySource ds claim ps depth hints fuel k kernelFuel read expected bytes = some ())
    (rho : Nat → BinderRead.Source α) (typed : MixedDeclarations.Typed ds rho)
    (holds : ∀ p ∈ ps, DirectFormula.original depth p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    DirectFormula.original depth claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  obtain ⟨c,w,rows,_,_,_,_,ran,passed⟩ := contents ds claim ps depth hints fuel k kernelFuel read expected bytes ok
  exact checked_source ds claim ps depth .disabled hints fuel w rows ran k kernelFuel c.weights passed rho typed holds

end NativeProof.MixedReceipt
