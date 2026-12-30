import DataErasedReceipts
import DataPackageLaws
import DataLemmaQuestions

/-! Replay source lemma declarations and function obligations separately.
    Declaration receipts certify those questions only. At every function
    use, independently discharge the instantiated conclusion. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.SourceProof
open Schema Receipts
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def lemmaName (l : Lemma) (seen : List Key) (g : Obligation) :=
  if g.cls == .lemmaLaw && g.site.isNone then
    s!"{l.name.modName}::{l.name.name}#d.lemma.{seen.count (key g)+1}"
  else identifier (LemmaQuestions.asFunc l) seen g

def associated (base : Cert.Bytes) (l : Lemma) : List Key → List File → List Obligation → Bool
  | _,[],[] => true
  | seen,x::xs,g::gs =>
    Receipts.binds base (lemmaName l seen g) x && associated base l (key g::seen) xs gs
  | _,_,_ => false

def declarations (p : Program) (base : Cert.Bytes) (files : List (List File)) :=
  decide (files.length = p.lemmas.length) && p.lemmas.zipIdx.all fun (l,i) =>
    (files[i]?).any fun fs => (LemmaQuestions.goals p i).any fun gs =>
      associated base l [] fs gs && Package.row Package.files (fs.map File.bytes) gs

def regular (rows : Rows) : Rows :=
  rows.map fun (i,gs) => (i,gs.filter (·.cls != .lemmaLaw))

def derived (p : Program) (rows : Rows) :=
  rows.all fun item => item.2.all fun g =>
    g.cls != .lemmaLaw || Universal.admits g || Laws.accepts p g

structure Proofs where
  base : Cert.Bytes
  lemmas : List (List File)
  functions : List (List File)

def verify (bs : Cert.Bytes) (level definitions : Nat → Nat) (fuel : Nat)
    (proof : Proofs) : Option (Program × Rows) := do
  let (p,rows) ← assemble (Calls.sureWith true) bs (fun _ => true) level fuel
  guard (wide p = wide (table p))
  guard (Laws.modeled p definitions)
  guard (declarations p proof.base proof.lemmas)
  guard (complete proof.base p proof.functions (regular rows))
  guard (derived p rows)
  return (p,rows)

variable {p : Program} {rows : Rows} {base bs : Cert.Bytes} {files : List (List File)}
    {level definitions : Nat → Nat} {fuel : Nat} {proof : Proofs}

def Proved [Meaning] (p : Program) : Prop :=
  ∀ i l, p.lemmas[i]? = some l →
    ∃ gs, LemmaQuestions.goals p i = some gs ∧ ∀ g ∈ gs, g.Valid p

theorem declared [Meaning] (ok : declarations p base files = true) : Proved p := by
  intro i l idx
  simp only [declarations,Bool.and_eq_true] at ok
  have hit := List.all_eq_true.mp ok.2 (l,i) (List.mem_zipIdx_iff_getElem?.mpr idx)
  simp only [Option.any_eq_true,Bool.and_eq_true] at hit
  obtain ⟨_,_,gs,made,_,valid⟩ := hit
  exact ⟨gs,made,Package.valid valid⟩

theorem endProved [Meaning] (ok : declarations p base files = true)
    {i : Nat} {l : Lemma} (idx : p.lemmas[i]? = some l) :
    ∃ entry final : Sym, ∀ e ∈ l.ensures, ∃ t,
      render p (final.env entry.cur) true e.prop = some t ∧
      (Obligation.mk none .lemmaLaw final.binders final.facts t).Valid p := by
  obtain ⟨_,made,valid⟩ := declared ok i l idx
  exact LemmaQuestions.conclusion idx made valid

theorem registered {l : Lemma} {seen : List Key} {fs : List File} {gs : List Obligation}
    (ok : associated base l seen fs gs = true) :
    fs.length = gs.length ∧ ∀ (j : Nat) x g, fs[j]? = some x → gs[j]? = some g →
      ∃ c, NativeProof.EvidenceRead.read x.bytes = some c ∧
        c.toExpected = ⟨"makoto-linear/4",base,
          lemmaName l (((gs.take j).map key).reverse ++ seen) g,x.goal⟩ := by
  induction fs generalizing seen gs with
  | nil =>
    cases gs <;> simp_all [associated]
  | cons a rest ih =>
    cases gs with
    | nil => contradiction
    | cons b tail =>
      simp only [associated,Bool.and_eq_true,Receipts.binds,Option.any_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨c,read,same⟩,more⟩ := ok
      obtain ⟨len,hit⟩ := ih more
      refine ⟨by simp [len],fun j x g xi gi => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at xi gi
        cases xi; cases gi
        exact ⟨c,read,by simpa using same⟩
      | succ j =>
        simpa using hit j x g xi gi

theorem instantiated [m : Meaning] (eqs : Follows p m)
    (ok : derived p rows = true) (valid : All p (regular rows)) : All p rows := by
  intro item mem g here
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok item mem) g here
  rcases Bool.or_eq_true_iff.mp h with first | law
  · rcases Bool.or_eq_true_iff.mp first with ordinary | universal
    · exact valid _ (List.mem_map_of_mem (f := fun x => (x.1,x.2.filter (·.cls != .lemmaLaw))) mem)
        g (List.mem_filter.mpr ⟨here,ordinary⟩)
    · exact Universal.valid universal
  · exact Laws.valid eqs law

theorem verified (ok : verify bs level definitions fuel proof = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → @Proved m p ∧ @All m p rows ∧ @Package.Correct m p := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,same,_,ground,_,lemmas,_,regular,_,calls,rfl,rfl⟩ := ok
  have total : ∀ m, Follows p m → @All m p rows := by
    intro m eqs
    letI := m
    exact instantiated eqs calls (Evidence.valid (covered regular))
  have existsM := Laws.existsMeaning ground
  obtain ⟨m,eqs⟩ := existsM
  have correct : ∀ n, Follows p n →
      (∀ q, Raw.Represents bs q ↔ q = p) ∧ @Package.Correct n p := by
    intro n h
    letI := n
    exact correctBytes (Calls.sureWithLend true) made same (total n h)
  refine ⟨(correct m eqs).1,⟨m,eqs⟩,fun n h => ?_⟩
  letI := n
  exact ⟨declared lemmas,total n h,(correct n h).2⟩

#print axioms declared
#print axioms endProved
#print axioms registered
#print axioms instantiated
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.SourceProof
