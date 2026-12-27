import HostFilesMainRows
import HostFilesRun
import HostNestedChecks

/-! The Files program starts in slot 7. Its nullary host callee
    invokes the comparison in slot 5 on the byte actually read. -/
namespace Makoto.S1.HostLive.StaticFlow.FilesMainRows
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {code body : Block}
  {rows questions : List Obligation}

def schedule (p : Schema.Program) :=
  (p.fns[7]?.any fun f => f.body.any fun code =>
    Sequence.chain p (Sequence.byNullary 6) code && Sequence.ticks max code == 34) &&
  (p.fns[6]?.any fun g => g.intrinsic.isNone && g.body.any fun body =>
    Sequence.Nested.plan p (Sequence.byValue 5) body && Sequence.allowance 2 body == 96)

def program (bs : List UInt8) :=
  (WindowRows.decode bs).any fun p => verify p && schedule p

def Correct (p : Schema.Program) :=
  ∀ base obs input w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
    (limit = false → 3 ≤ b.depth ∧ 3298 ≤ b.steps ∧ 32984 ≤ fuel) →
      Machine.VC.satisfies p 7 [] input obs w b fuel limit
        (@FilesRows.result (HostQuestions.Fixed.extend p obs base))

theorem runs (bundle : Bundle p) (main : Caller p f code rows)
    (mid : FilesRows.Caller p g body questions) (ok : schedule p = true) :
    Correct p := by
  obtain ⟨leaf,block,gs,target⟩ := bundle.files.leaf
  simp only [schedule,main.fn,main.body,mid.fn,mid.body,Option.any_some,
    Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨chain,ticks⟩,ordinary,plan,bound⟩ := ok
  intro base obs input w b depth limit fuel enough
  letI := HostQuestions.Fixed.extend p obs base
  have proof := target
  have helper : Sequence.Nested.Helper p 5 2 := by
    refine ⟨leaf,block,gs,proof.fn,proof.decl,proof.ordinary,proof.params,proof.finite,proof.body,
      proof.checked,proof.generated,proof.valid,?_⟩
    intro v _ _
    rw [← proof.size]
    exact Sequence.valueBound p leaf _ proof.line
  obtain ⟨good,requires⟩ := main.entry
  have signature : IntegerEntry.nullary p 7 .U8 = true := by
    simp [IntegerEntry.nullary,main.fn,main.params,main.requires,main.ret]
  obtain ⟨h,index,accepted⟩ := member (i := 6) main.selected (by simp)
  rw [mid.fn] at index
  cases index
  have prep := (Sequence.nullaryBoot accepted mid.fn mid.params mid.body depth input).1
  apply IntegerEntry.integerResult signature
  apply functionIff.mp
  apply condition (bound := Sequence.allowance (Sequence.allowance 2 body) code)
    main.selected (by simp) main.fn main.body good depth
  · exact Sequence.nestedChecks main.selected main.fn (HostQuestions.Fixed.extendAgrees p obs base)
      chain (fun _ => main.initial good requires) mid.fn ordinary mid.params mid.body plan
      (fun pre => mid.initial mid.entry.1 pre prep) helper
  · intro total
    obtain ⟨room,steps,time⟩ := enough total
    rw [bound,Sequence.allowance,ticks]
    exact ⟨⟨96,larger (by omega) main.scan⟩,steps,time⟩

theorem certified {bs : List UInt8} (ok : program bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Bundle p ∧ p.entry = some 7 ∧ Correct p := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  obtain ⟨good,test⟩ := Bool.and_eq_true_iff.mp pass
  have bundle := verified good
  obtain ⟨f,code,rows,main⟩ := bundle.caller
  obtain ⟨g,body,questions,mid⟩ := bundle.files.caller
  exact ⟨p,uniqueAt decoded,bundle,main.origin,runs bundle main mid test⟩

#print axioms runs
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.FilesMainRows
