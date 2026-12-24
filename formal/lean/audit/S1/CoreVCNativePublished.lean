import CoreVCNativeLedger

/-! Link a decoded ledger and named evidence files to the regenerated
Core program. File order is immaterial. A successful run requires the
exact set of names and the exact order of obligation IDs and kinds. -/
namespace Makoto.S1.CoreVC.Native.Published
open Bridge NativeProof EvidenceReplay Windows Verify CoreJson
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev Files := List (String × Bytes)

structure Package where
  core : List UInt8
  ofuda : List UInt8
  files : Files

def attach (files : Files) : List Row → Option (List Receipt)
  | [] => some []
  | r :: rs => do
    let b ← files.lookup r.file
    return ⟨r.goal,b⟩ :: (← attach files rs)

def Associated (files : Files) (rows : List Row) (rs : List Receipt) : Prop :=
  rows.map (fun r => (r.goal,files.lookup r.file)) = rs.map (fun b => (b.digest,some b.bytes))

/-- Associate every payload to its own index entry. -/
theorem attached {files : Files} {rows : List Row} {receipts : List Receipt}
    (ok : attach files rows = some receipts) :
    Associated files rows receipts := by
  induction rows generalizing receipts with
  | nil => simp [attach] at ok; subst receipts; rfl
  | cons r rs ih =>
    simp only [attach,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨b,read,bs,rest,rfl⟩ := ok
    unfold Associated at *
    simp only [List.map_cons,read,ih rest]

abbrev Aligned (files : Files) (rows : List Row) (gs : List Goal) : Prop :=
  rows.map (fun r => (r.id,r.kind)) = gs.map (fun g => (g.id,g.kind)) ∧
  (rows.map Row.file).Nodup ∧ (rows.map Row.file).Perm (files.map Prod.fst)

def assemble (xs : List UInt8) (base : Bytes) (gs : List Goal) (rs : List Receipt) : Packet :=
  ⟨xs,2,gs.map Goal.lines,base,rs⟩

def inspect (k : DirectAffineGoal.Kernel) (x : Package) : Option Bool := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← decode doc
  let tree ← Verify.parse 256 x.core
  let p ← Schema.decode tree
  let gs ← (Auto.mode p).goals p 32
  let rs ← attach x.files h.rows
  return decide (CoreBytes.encode 256 doc = some (packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (packBytes x.core) ∧ Aligned x.files h.rows gs) &&
    Auto.check k (assemble x.core h.base gs rs)

def check (k : DirectAffineGoal.Kernel) (x : Package) : Bool := (inspect k x).getD false

variable {k : DirectAffineGoal.Kernel} {x : Package}

theorem check_iff : check k x = true ↔
    ∃ doc h tree p gs rs,
      Verify.parse 256 x.ofuda = some doc ∧ decode doc = some h ∧
      Verify.parse 256 x.core = some tree ∧ Schema.decode tree = some p ∧
      (Auto.mode p).goals p 32 = some gs ∧ attach x.files h.rows = some rs ∧
      CoreBytes.encode 256 doc = some (packBytes x.ofuda) ∧
      CoreBytes.encode 256 tree = some (packBytes x.core) ∧ Aligned x.files h.rows gs ∧
      Auto.check k (assemble x.core h.base gs rs) = true := by
  have eq : check k x = true ↔ inspect k x = some true := by
    unfold check
    cases inspect k x <;> simp
  rw [eq]
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨doc,r,h,d,tree,t,p,s,gs,g,rs,a,⟨e,f,b⟩,ok⟩
    exact ⟨doc,h,tree,p,gs,rs,r,d,t,s,g,a,e,f,b,ok⟩
  · rintro ⟨doc,h,tree,p,gs,rs,r,d,t,s,g,a,e,f,b,ok⟩
    exact ⟨doc,r,h,d,tree,t,p,s,gs,g,rs,a,⟨e,f,b⟩,ok⟩

theorem identities {z : Packet} {p : Schema.Program} {gs : List Goal}
    (ok : Auto.check k z = true)
    (project : CoreBytes.Projected (packBytes z.core) Schema.decode p)
    (gen : (Auto.mode p).goals p 32 = some gs) :
    gs.length = z.receipts.length ∧ (z.receipts.map Receipt.bytes).Nodup ∧
      (z.receipts.map Receipt.bytes).mapM identityOf = some (sequenceOf z.base gs z.receipts) := by
  obtain ⟨q,_,proj,verified⟩ := Auto.verified ok
  cases proj.unique project
  obtain ⟨_,_,accepted⟩ := Verify.check_iff.mp verified
  obtain ⟨_,_,seen,regen,_,_,_,_,rest⟩ := Verify.inventory accepted
  cases seen.unique project
  cases Option.some.inj (regen.symm.trans gen)
  exact rest

theorem sound (ok : check k x = true) :
    ∃ doc h p gs rs,
      Verify.parse 256 x.ofuda = some doc ∧
      (∀ m, CoreBytes.Projected (packBytes x.ofuda) decode m ↔ m = h) ∧
      clean doc h.rows.length = true ∧
      (∃ js, entries doc = some js ∧ js.length = h.rows.length ∧ ∀ j ∈ js, cleanRow j = true) ∧
      (∀ q, CoreBytes.Projected (packBytes x.core) Schema.decode q ↔ q = p) ∧
      (Auto.mode p).goals p 32 = some gs ∧ Aligned x.files h.rows gs ∧
      Associated x.files h.rows rs ∧
      gs.length = rs.length ∧ (rs.map Receipt.bytes).Nodup ∧
      (rs.map Receipt.bytes).mapM identityOf = some (sequenceOf h.base gs rs) ∧ Valid gs ∧ Auto.Correct p := by
  obtain ⟨doc,h,tree,p,gs,rs,parse,dec,_,read,regen,bound,enc,encoded,aligned,passed⟩ :=
    check_iff.mp ok
  have hd : CoreBytes.Projected (packBytes x.ofuda) decode h := ⟨256,doc,enc,dec⟩
  have program : CoreBytes.Projected (packBytes x.core) Schema.decode p := ⟨256,tree,encoded,read⟩
  obtain ⟨q,gs',seen,gen,_,_,_,valid,exec⟩ := Auto.sound passed
  cases (seen p).mp program
  cases Option.some.inj (gen.symm.trans regen)
  obtain ⟨len,diff,sequence⟩ := identities passed program regen
  obtain ⟨cleanDoc,cleanRows⟩ := decoded_clean dec
  refine ⟨doc,h,_,_,rs,parse,?_,cleanDoc,cleanRows,seen,regen,aligned,attached bound,len,diff,sequence,valid,
    Auto.outcomes exec⟩
  intro m
  exact ⟨fun yes => yes.unique hd,fun e => e.symm ▸ hd⟩

theorem total (ok : check k x = true) :
    (∃ p, CoreBytes.Projected (packBytes x.core) Schema.decode p) ∧
      ∀ q, CoreBytes.Projected (packBytes x.core) Schema.decode q → Auto.Correct q := by
  obtain ⟨_,_,p,_,_,_,_,_,_,read,_,_,_,_,_,_,_,correct⟩ := sound ok
  refine ⟨⟨p,(read p).mpr rfl⟩,?_⟩
  intro q projected
  cases (read q).mp projected
  exact correct

#print axioms attached
#print axioms check_iff
#print axioms identities
#print axioms sound
#print axioms total
end Makoto.S1.CoreVC.Native.Published
