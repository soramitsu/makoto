import HostNestedBorrow
import HostVectorRows
import HostCryptoCover
import HostSignRun

/-! The first program entry starts above two nullary functions.
    Both can perform host effects. A fourth activation receives the
    mutable output buffers and returns to the sign function. -/
namespace Makoto.S1.HostLive.StaticFlow.CryptoRun
open Schema Raw Full Goal Machine.VC Sequence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j depth cost : Nat}
  {f g : Func} {code body : Block} {rows : List Obligation}
  {b : Raw.Budget} {obs : Machine.Obs}

abbrev slots := [8,5,6,7]

def schedule (p : Schema.Program) :=
  (p.fns[8]?.any fun f => f.body.any fun code =>
    chain p (byNullary 5) code && ticks max code == 2) &&
  (p.fns[5]?.any fun f => f.body.any fun code =>
    chain p (byNullary 6) code && Nested.plan p (byNullary 6) code && ticks max code == 17) &&
  (p.fns[6]?.any fun f => f.body.any fun code => Nested.plan p (byMutable 7) code)

private theorem prepare {j : Nat} (sel : selection p slots = true) (mem : j ∈ slots)
    (fn : p.fns[j]? = some g) (params : g.params = []) (body : g.body = some code)
    (positive : 0 < b.depth) :
    Calls.prepare p g [] = some (Goal.loaded g []) := by
  obtain ⟨h,index,accepted⟩ := member sel mem
  rw [fn] at index
  cases index
  exact (nullaryBoot accepted fn params body positive Calls.noInput).1

theorem signChild [Meaning] (sel : selection p slots = true)
    (sign : SignRows.Caller p f code rows)
    (timing : SignRows.schedule p = true) (paths : schedule p = true)
    (bundle : SignRows.Bundle p)
    (positive : 0 < b.depth) (agree : HostQuestions.Fixed.Agrees p obs) :
    Nested.Callee p slots 6 f code b obs 57 := by
  obtain ⟨g,h,qs,leaf⟩ := bundle.leaf
  simp only [SignRows.schedule,sign.fn,sign.body,Option.any_some,Bool.and_eq_true,beq_iff_eq] at timing
  have ready := (Bool.and_eq_true_iff.mp paths).2
  simp only [sign.fn,sign.body,Option.any_some] at ready
  have prep := prepare sel (by simp [slots]) sign.fn sign.params sign.body positive
  rw [← timing.2.2]
  exact Nested.borrowed sel sign.fn sign.params agree ready
    (fun pre => sign.initial sign.entry.1 pre prep) leaf.fn leaf.ordinary leaf.params
    leaf.slices leaf.body leaf.recognized leaf.away leaf.walk leaf.valid

theorem vectorsChild [Meaning] (vectors : VectorRows.Caller p 5 2 f code rows)
    (paths : schedule p = true)
    (fn : p.fns[6]? = some g) (plain : g.intrinsic = none)
    (params : g.params = []) (block : g.body = some body)
    (positive : 0 < b.depth) (agree : HostQuestions.Fixed.Agrees p obs)
    (child : Nested.Callee p slots 6 g body b obs 57) :
    Nested.Callee p slots 5 f code b obs 986 := by
  have ready := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp paths).1).2
  simp only [vectors.fn,vectors.body,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ready
  have prep := prepare vectors.selected (by simp [slots]) vectors.fn vectors.params vectors.body positive
  have count : allowance 57 code = 986 := by rw [allowance,ready.2]
  rw [← count]
  exact Nested.ordinary vectors.selected vectors.fn vectors.params agree ready.1.2
    (fun pre => vectors.initial vectors.entry.1 pre prep) fn plain params block child

theorem fromChild [base : Meaning] (caller : VectorRows.Caller p i depth f code rows)
    (inside : i ∈ slots)
    (direct : SignRows.directContract f = true)
    (ok : chain p (byNullary j) code = true)
    (fn : p.fns[j]? = some g) (plain : g.intrinsic = none)
    (params : g.params = []) (block : g.body = some body)
    (callee : ∀ obs (b : Raw.Budget), 0 < b.depth →
      @Nested.Callee (HostQuestions.Fixed.extend p obs base) p slots j g body b obs cost) :
    CryptoCover.Result p i := by
  intro q program index _ args good _
  rw [caller.fn] at index
  cases index
  have nil : args = [] := List.length_eq_zero_iff.mp (by rw [good.count,caller.params]; rfl)
  subst args
  let bound := allowance cost code
  refine ⟨depth+1,bound,10*bound+4,Nat.succ_pos _,?_⟩
  intro input obs w b positive limit n enough
  letI := HostQuestions.Fixed.extend p obs base
  have sat : satisfies p i [] input obs w b n limit (Sequence.promises []) := by
    apply functionIff.mp
    apply condition (bound := bound) caller.selected inside caller.fn caller.body good positive
    · exact Nested.rootChecks caller.selected caller.fn (HostQuestions.Fixed.extendAgrees p obs base)
        ok (fun _ => caller.initial good caller.entry.2) fn plain params block (callee obs b positive)
    · intro total
      obtain ⟨room,steps,time⟩ := enough total
      exact ⟨⟨96,larger (by omega) caller.scan⟩,steps,time⟩
  apply Wrapper.consequence caller.fn sat
  exact fun _ _ _ _ post => SignRows.post direct post

#print axioms signChild
#print axioms vectorsChild
#print axioms fromChild
end Makoto.S1.HostLive.StaticFlow.CryptoRun
