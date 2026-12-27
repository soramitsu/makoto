import DataSpecQuestions
import HostWindowRows

/-! The three private specification functions in Crypto project the first
    input sequence. Their declared result refinement is exactly the byte
    condition on that sequence. No host observation or length assumption
    is needed to establish these declaration questions. -/
namespace Makoto.S1.HostLive.StaticFlow.CryptoSpecs
open Schema Raw Full Goal HostQuestions
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Remaining parameter carriers after the first byte sequence. -/
def table : List (HostOp × List Schema.Ty) :=
  [(.X25519Public,[]),
   (.Argon2id,[.Int .Usize,byteSlice,.Int .U32,.Int .U32,.Int .U32]),
   (.BlsSign,[byteSlice,.Int .Usize,byteSlice,byteSlice])]

def binders (tail : List Schema.Ty) : List Var :=
  (byteSlice::tail).zipIdx.map fun (ty,i) => ⟨i,ty,.version i 0⟩

def conditionAt (v : Var) : Term :=
  match v.ty with
  | .Int t => (Term.var v.name).range t
  | _ => byteFacts (.var v.name)

def first : Term := byteFacts (.var (.free 0 byteSlice))

def matchesRow (tail : List Schema.Ty) (q : SpecQuestions.Question) : Bool :=
  let o := q.obligation
  q.refinement && decide (o.site = none ∧ o.cls = .postcondition ∧
    o.binders = binders tail ∧ o.hyps = (binders tail).map conditionAt ∧ o.claim = first)

def check (p : Schema.Program) (i : Nat) : Bool :=
  (table[i]?).any fun (op,tail) =>
    (p.specFns[i]?).any fun s => Fixed.projection op s &&
      (SpecQuestions.goals p i).any fun
        | [q] => matchesRow tail q
        | _ => false

def verify (p : Schema.Program) : Bool :=
  p.package == "crypto" && p.specFns.length == 3 && (List.range 3).all (check p)

structure Projection (p : Schema.Program) (i : Nat) (s : SpecFn) (q : SpecQuestions.Question) : Prop where
  declared : p.specFns[i]? = some s
  generated : SpecQuestions.goals p i = some [q]
  exactRow : ∃ op tail, table[i]? = some (op,tail) ∧ Fixed.projection op s = true ∧
    matchesRow tail q = true
  refinement : q.refinement = true
  valid : ∀ [m : Meaning], @Obligation.Valid m p q.obligation

structure Bundle (p : Schema.Program) : Prop where
  package : p.package = "crypto"
  size : p.specFns.length = 3
  each : ∀ i, i < p.specFns.length → ∃ s q, Projection p i s q

variable {p : Schema.Program} {i : Nat} {s : SpecFn} {q : SpecQuestions.Question}

theorem valid [Meaning] {tail : List Schema.Ty} (ok : matchesRow tail q = true) :
    q.obligation.Valid p := by
  simp only [matchesRow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,hyps,claim⟩ := ok
  intro ρ _ facts
  rw [claim]
  apply facts
  rw [hyps]
  exact List.mem_cons_self ..

theorem verified (ok : verify p = true) : Bundle p := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  refine ⟨ok.1.1,ok.1.2,?_⟩
  intro i lt
  have one := ok.2 i (by rwa [← ok.1.2])
  simp only [check,Option.any_eq_true,Bool.and_eq_true,Prod.exists] at one
  obtain ⟨op,tail,here,s,decl,proj,qs,made,accepted⟩ := one
  split at accepted <;> try contradiction
  exact ⟨s,_,decl,made,⟨op,tail,here,proj,accepted⟩,(Bool.and_eq_true_iff.mp accepted).1,
    fun {_} => valid accepted⟩

/-- Under an integer-list assignment, the actual conclusion holds exactly
    when each element at an in-bounds index is between zero and 255. -/
theorem Projection.range [Meaning] (row : Projection p i s q) {ρ : Valuation} {xs : List Int}
    (read : ρ (.free 0 byteSlice) = bytes xs) :
    q.obligation.claim.holds p ρ ↔ HostBuffers.BytesOK xs := by
  obtain ⟨_,_,_,_,ok⟩ := row.exactRow
  simp only [matchesRow,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [ok.2.2.2.2.2,first]
  refine ⟨?_,fun bounds => typedBytes bounds read⟩
  rw [byteFacts,Term.holdsAll]
  intro fact j nonneg lt
  have atJ := fact (.int j) .math
  have bound : j < ((bytes xs).children.length : Int) := by simpa [Seq.len,bytes] using lt
  simp only [Term.holdsImp,Term.holdsLe,Term.holdsLt,Term.valVar,Term.valInt,Term.valLen,
    Image.numInt,Valuation.with,reduceCtorEq,ite_false,ite_true,read] at atJ
  have fit := atJ nonneg bound
  simp only [Term.range,Term.holdsAnd,Term.holdsLe,Term.valInt,Term.valGet,Term.valVar,
    Valuation.with,reduceCtorEq,ite_false,ite_true,Image.numInt,read,atIndex nonneg lt] at fit
  exact fit

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

#print axioms checked
#print axioms Projection.range
end Makoto.S1.HostLive.StaticFlow.CryptoSpecs
