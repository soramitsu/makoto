import HostLentChecks
import HostSignRows
import HostIntegerEntry

/-! The sign entry returns a checked status even on the path that
    supplies an undersized output slice. The byte theorem quantifies
    over all admitted implementations and response tapes. -/
namespace Makoto.S1.HostLive.StaticFlow.SignRows
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {code : Block} {rows : List Obligation}

def clause (c : Clause) : Bool :=
  match c.prop with
  | ⟨.Binary .Or
      ⟨.Binary .Eq ⟨.Result,.Int .U8,_⟩ ⟨.Int "0",.Int .U8,_⟩,.Bool,_⟩
      ⟨.Binary .Eq ⟨.Result,.Int .U8,_⟩ ⟨.Int "3",.Int .U8,_⟩,.Bool,_⟩,.Bool,_⟩ => true
  | _ => false

def schedule (p : Schema.Program) :=
  p.fns[6]?.any fun f => f.ensures.any clause && f.body.any fun code =>
    Sequence.chain p (Sequence.byMutable 7) code && Sequence.allowance 2 code == 57

def program (bs : List UInt8) :=
  (WindowRows.decode bs).any fun p => verify p && schedule p

theorem result [Meaning] {s : Store} {z : Int}
    (ok : f.ensures.any clause = true) (post : Goal.Promises p f [] s (number z .U8)) :
    z = 0 ∨ z = 3 := by
  obtain ⟨c,mem,test⟩ := List.any_eq_true.mp ok
  have valid := post c mem
  unfold clause at test
  split at test <;> try contradiction
  rename_i found
  rw [found] at valid
  have zero : ("0".toInt?).getD 0 = 0 := by cbv
  have three : ("3".toInt?).getD 0 = 3 := by cbv
  simpa [mean,meanBinary,zero,three,judgedYes,isBool,Static.strip,
    finals,image,number,label,Image.int] using valid

def signStatus [Meaning] : Contract :=
  fun q g c m u v => Sequence.promises [] q g c m u v ∧
    (v = number 0 .U8 ∨ v = number 3 .U8)

def Correct (p : Schema.Program) :=
  ∀ base obs input w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
    (limit = false → 2 ≤ b.depth ∧ 57 ≤ b.steps ∧ 574 ≤ fuel) →
      Machine.VC.satisfies p 6 [] input obs w b fuel limit
        (@signStatus (HostQuestions.Fixed.extend p obs base))

theorem runs (bundle : Bundle p) (caller : Caller p f code rows)
    (ok : schedule p = true) : Correct p := by
  obtain ⟨g,h,qs,leaf⟩ := bundle.leaf
  simp only [schedule,caller.fn,caller.body,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨ensures,chain,time⟩ := ok
  intro base obs input w b depth limit fuel enough
  letI := HostQuestions.Fixed.extend p obs base
  obtain ⟨good,requires⟩ := caller.entry
  have signature : IntegerEntry.nullary p 6 .U8 = true := by
    simp [IntegerEntry.nullary,caller.fn,caller.params,caller.requires,caller.ret]
  have run : Machine.VC.satisfies p 6 [] input obs w b fuel limit (Sequence.promises []) := by
    apply functionIff.mp
    apply condition (bound := Sequence.allowance 2 code) caller.selected (by simp) caller.fn
      caller.body good depth
    · exact Sequence.mutableChecks caller.selected caller.fn (HostQuestions.Fixed.extendAgrees p obs base)
        chain (fun _ => caller.initial good requires) leaf.fn leaf.ordinary leaf.params leaf.slices
        leaf.body (Wrapper.parts leaf.recognized).2.1 leaf.away leaf.walk leaf.valid
    · intro total
      obtain ⟨room,steps,ticks⟩ := enough total
      rw [time]
      exact ⟨⟨96,larger (by omega) caller.scan⟩,steps,ticks⟩
  apply Wrapper.consequence caller.fn (IntegerEntry.integerResult signature run)
  rintro c m u v ⟨post,z,rfl,_⟩
  exact ⟨post,(result ensures post).imp (fun eq => by rw [eq]) (fun eq => by rw [eq])⟩

theorem certified {bs : List UInt8} (ok : program bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ Bundle p ∧ Correct p := by
  obtain ⟨p,read,pass⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  obtain ⟨rows,steps⟩ := Bool.and_eq_true_iff.mp pass
  have bundle := verified rows
  obtain ⟨_,_,_,caller⟩ := bundle.caller
  exact ⟨p,uniqueAt decoded,bundle,runs bundle caller steps⟩

#print axioms result
#print axioms runs
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.SignRows
