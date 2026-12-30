import DataErasedEvidence
import DataPackageFiles

/-! A receipt file must match its regenerated function, site, class
    and ordinal, and the base and goal digest from the release table.
    The arithmetic proof uses the current decoded obligation. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Receipts
open Schema NativeProof
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

structure File where
  goal : Cert.Bytes
  bytes : Cert.Bytes

def word : Class → String
  | .overflow => "overflow" | .divZero => "div_zero" | .shift => "shift" | .bounds => "bounds"
  | .variant => "variant" | .unreachable => "unreachable" | .postcondition => "postcondition"
  | .precondition => "precondition" | .invariantEntry => "invariant_entry"
  | .invariantPreserved => "invariant_preserved" | .termination => "termination"
  | .specWf => "spec_wf" | .assertion => "assert" | .lemmaLaw => "lemma_law"

abbrev Key := Option Nat × String

def key (g : Obligation) : Key := (g.site,word g.cls)

def identifier (f : Func) (seen : List Key) (g : Obligation) :=
  let place := match g.site with | none => "d" | some i => s!"s{i}"
  s!"{f.name.modName}::{f.name.name}#{place}.{word g.cls}.{seen.count (key g)+1}"

def binds (base : Cert.Bytes) (name : String) (file : File) : Bool :=
  (EvidenceRead.read file.bytes).any fun e =>
    decide (e.toExpected = ⟨"makoto-linear/4",base,name,file.goal⟩)

def row (base : Cert.Bytes) (f : Func) :
    List Key → List File → List Obligation → Bool
  | _,[],[] => true
  | seen,x::xs,g::gs =>
    binds base (identifier f seen g) x && Package.files.check x.bytes g &&
      row base f (key g :: seen) xs gs
  | _,_,_ => false

def complete (base : Cert.Bytes) (p : Program) : List (List File) → Rows → Bool
  | [],[] => true
  | fs::rest,(i,gs)::more =>
    (p.fns[i]?).any (fun f => row base f [] fs gs) && complete base p rest more
  | _,_ => false

def verify (bs base : Cert.Bytes) (level : Nat → Nat) (fuel : Nat)
    (proofs : List (List File)) : Option (Program × Rows) := do
  let (p,rows) ← assemble (Calls.sureWith true) bs (fun _ => true) level fuel
  guard (wide p = wide (table p))
  guard (complete base p proofs rows)
  return (p,rows)

variable {base : Cert.Bytes} {f : Func} {seen : List Key} {fs : List File} {gs : List Obligation}
    {proofs : List (List File)} {rows : Rows} {p : Program} {bs : Cert.Bytes} {level : Nat → Nat}
    {fuel : Nat}

theorem paired (ok : row base f seen fs gs = true) :
    fs.length = gs.length ∧ ∀ j x g, fs[j]? = some x → gs[j]? = some g →
      ∃ c, EvidenceRead.read x.bytes = some c ∧
        c.toExpected = ⟨"makoto-linear/4",base,
          identifier f (((gs.take j).map key).reverse ++ seen) g,x.goal⟩ ∧
        Package.files.check x.bytes g = true := by
  induction fs generalizing seen gs with
  | nil =>
    cases gs <;> simp_all [row]
  | cons a rest ih =>
    cases gs with
    | nil => contradiction
    | cons b tail =>
      simp only [row,Bool.and_eq_true,binds,Option.any_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨c,read,same⟩,valid⟩,more⟩ := ok
      obtain ⟨len,hit⟩ := ih more
      refine ⟨by simp [len],fun j x g xi gi => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at xi gi
        cases xi; cases gi
        exact ⟨c,read,by simpa using same,valid⟩
      | succ j =>
        simpa using hit j x g xi gi

theorem addressed (ok : complete base p proofs rows = true) :
    proofs.length = rows.length ∧
    ∀ (a i : Nat) files goals, proofs[a]? = some files → rows[a]? = some (i,goals) →
      ∃ fn, p.fns[i]? = some fn ∧ row base fn [] files goals = true := by
  induction rows generalizing proofs with
  | nil =>
    cases proofs <;> simp_all [complete]
  | cons item tail ih =>
    obtain ⟨i,gs⟩ := item
    cases proofs with
    | nil => contradiction
    | cons fs more =>
      simp only [complete,Bool.and_eq_true,Option.any_eq_true] at ok
      obtain ⟨⟨fn,here,done⟩,other⟩ := ok
      obtain ⟨len,rest⟩ := ih other
      refine ⟨by simp [len],fun a j files goals file selected => ?_⟩
      cases a with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at file selected
        obtain ⟨rfl,rfl⟩ := selected
        cases file
        exact ⟨fn,here,done⟩
      | succ a => exact rest a j files goals file selected

/-- Every accepted file occupies the required position. In particular,
    moving a proof to a different occurrence of the same class at the
    same site must also pass the identity check for that occurrence. -/
theorem bound (ok : verify bs base level fuel proofs = some (p,rows))
    {a i j : Nat} {x : File} {g : Obligation} (here : proofs[a]? = some fs)
    (atRow : rows[a]? = some (i,gs)) (file : fs[j]? = some x) (member : gs[j]? = some g) :
    ∃ fn c, p.fns[i]? = some fn ∧ EvidenceRead.read x.bytes = some c ∧
      c.toExpected = ⟨"makoto-linear/4",base,identifier fn ((gs.take j).map key).reverse g,x.goal⟩ ∧
      Package.files.check x.bytes g = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,_,_,_,_,all,rfl,rfl⟩ := ok
  obtain ⟨fn,present,checked⟩ := (addressed all).2 a i fs gs here atRow
  obtain ⟨c,read,same,passed⟩ := (paired checked).2 j x g file member
  exact ⟨fn,c,present,read,by simpa using same,passed⟩

theorem replayed (ok : row base f seen fs gs = true) :
    Package.row Package.files (fs.map File.bytes) gs = true := by
  induction fs generalizing seen gs with
  | nil => cases gs <;> first | rfl | contradiction
  | cons a rest ih =>
    cases gs with
    | nil => contradiction
    | cons b tail =>
      simp only [row,Bool.and_eq_true] at ok
      exact (Bool.and_eq_true _ _).mpr ⟨ok.1.2,ih ok.2⟩

theorem covered (ok : complete base p proofs rows = true) :
    Evidence.complete Package.files (proofs.map (·.map File.bytes)) rows = true := by
  induction rows generalizing proofs with
  | nil => cases proofs <;> first | rfl | contradiction
  | cons item tail ih =>
    obtain ⟨i,gs⟩ := item
    cases proofs with
    | nil => contradiction
    | cons fs more =>
      simp only [complete,Bool.and_eq_true,Option.any_eq_true] at ok
      obtain ⟨⟨_,_,done⟩,other⟩ := ok
      exact (Bool.and_eq_true _ _).mpr ⟨replayed done,ih other⟩

theorem verified [Meaning] (ok : verify bs base level fuel proofs = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Package.Correct p := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,made,_,same,_,all,rfl,rfl⟩ := ok
  exact correctBytes (Calls.sureWithLend true) made same (Evidence.valid (covered all))

#print axioms paired
#print axioms addressed
#print axioms bound
#print axioms replayed
#print axioms covered
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Receipts
