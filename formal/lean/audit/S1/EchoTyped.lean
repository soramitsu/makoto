import EchoShiftTyped
import EchoFrameTyped
import EchoTestEntries

/-! Eliminate the validity, precondition and interpretation premises
    for six entries in one checked Echo program. All results concern
    the original code and the same canonical bytes. -/
namespace Makoto.S1.Raw.Full.Goal.EchoTyped
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def check (p : Program) :=
  (EchoTestEntries.declarations p && EchoSelection.check p) &&
  (p.fns[6]?.any fun f => EchoShiftInput.check p f && EchoShiftInput.output f) &&
  (p.fns[20]?.any fun f => EchoFrameInput.check p f && EchoFrameInput.contract f.ensures)

def verify (bs : List UInt8) := (Subset.readCore bs).any check

def Returns (p : Program) (i : Nat) (args : List Value) (post : Calls.Good → Prop) : Prop :=
  ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧
    ∀ stream, ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.enter p i args b fuel stream = .success out ∧
          post out ∧ Calls.Ensures p i args b fuel out stream

def Parses (p : Program) := ∀ xs, EchoParse.Bytes xs → xs.length < 2^64 →
  Returns p 17 [EchoParse.input xs] fun out =>
    out.value = EchoParse.output (EchoPortLiteral.answer xs)

def Frames (p : Program) := ∀ xs limit, EchoParse.Bytes xs → xs.length < 2^64 →
  limit < 2^64 → Returns p 20 (EchoFrameInput.args xs limit) fun out =>
    out.value = number (EchoFrameInput.expected xs limit) .Usize ∧
    out.memory.live.store.locals[0]? = some (EchoParse.input xs)

def Shifts (p : Program) := ∀ xs k used, EchoParse.Bytes xs → xs.length < 2^64 →
  k ≤ used → used ≤ xs.length → Returns p 6 (EchoShiftInput.args xs k used) fun out =>
    out.value = Full.unit ∧ ∃ ys, out.memory.live.store.locals[0]? = some (EchoParse.input ys) ∧
      EchoParse.Bytes ys ∧ ys.length = xs.length ∧
      ∀ i : Int, 0 ≤ i → i < (used : Int) - k →
        Makoto.Seq.get ys i = Makoto.Seq.get xs (i + k)

variable {bs : List UInt8} {p : Program}

theorem parses (same : ∀ q, Represents bs q ↔ q = p)
    (ok : EchoRows.verify EchoRows.allRows bs 17 = true) : Parses p := by
  obtain ⟨q,f,code,_,repr,idx,body,_,⟨m,follows⟩,runs⟩ := EchoRows.certified ok
  have eq := (same q).mp ((repr q).mpr rfl)
  subst q
  intro xs safe short
  refine ⟨f,code,idx,body,fun stream => ?_⟩
  obtain ⟨d,t,exec⟩ := (@runs m follows).2 xs safe short stream
  refine ⟨d,t,fun b depth steps fuel room => ?_⟩
  obtain ⟨out,o,done,result,returned,_,_,post⟩ := exec b depth steps fuel room
  rw [EchoPortLiteral.unique safe returned] at result
  exact ⟨out,done,result,post⟩

theorem frames (same : ∀ q, Represents bs q ↔ q = p)
    (ok : EchoFrameInput.verified bs = true) : Frames p := by
  obtain ⟨q,f,code,repr,idx,body,runs⟩ := EchoFrameInput.executes ok
  have eq := (same q).mp ((repr q).mpr rfl)
  subst q
  intro xs limit safe short small
  refine ⟨f,code,idx,body,fun stream => ?_⟩
  obtain ⟨d,t,exec⟩ := runs xs limit safe short small stream
  refine ⟨d,t,fun b depth steps fuel room => ?_⟩
  obtain ⟨out,done,result,kept,post⟩ := exec b depth steps fuel room
  exact ⟨out,done,⟨result,kept⟩,post⟩

theorem shifts (same : ∀ q, Represents bs q ↔ q = p)
    (ok : EchoShiftInput.verified bs = true) : Shifts p := by
  obtain ⟨q,f,code,repr,idx,body,⟨m,follows⟩,runs⟩ := EchoShiftInput.total ok
  have eq := (same q).mp ((repr q).mpr rfl)
  subst q
  intro xs k used safe short lo hi
  refine ⟨f,code,idx,body,fun stream => ?_⟩
  obtain ⟨d,t,exec⟩ := @runs m follows xs k used safe short lo hi stream
  refine ⟨d,t,fun b depth steps fuel room => ?_⟩
  obtain ⟨out,ys,done,result,store,bytes,size,moved,_,post⟩ := exec b depth steps fuel room
  exact ⟨out,done,⟨result,ys,store,bytes,size,moved⟩,post⟩

theorem certified (ok : verify bs = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧ p.package = "echo" ∧
      (∃ m, Follows p m) ∧
      (∀ [m : Meaning], Follows p m → Subset.AllGoals p EchoSelection.slots.contains) ∧
      Parses p ∧ Frames p ∧ Shifts p ∧
      ∀ i ∈ EchoTestEntries.callers, EchoTestEntries.Entry p i := by
  obtain ⟨p,read,checked⟩ := (Option.any_eq_true ..).mp ok
  simp only [check,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨decl,select⟩,shift⟩,frame⟩ := checked
  have callers : EchoTestEntries.verify bs = true :=
    (Option.any_eq_true ..).mpr ⟨p,read,Bool.and_eq_true_iff.mpr ⟨decl,select⟩⟩
  obtain ⟨q,repr,package,model,valid,entries⟩ := EchoTestEntries.certified callers
  simp only [EchoSelection.check,Bool.and_eq_true] at select
  obtain ⟨⟨⟨⟨xs,ys⟩,ports⟩,_⟩,_⟩ := select
  simp only [EchoPortLiteral.check,Bool.and_eq_true] at ports
  refine ⟨q,repr,package,model,@valid,parses repr ?_,frames repr ?_,shifts repr ?_,entries⟩
  · exact (Option.any_eq_true ..).mpr ⟨p,read,ports.1.2⟩
  · exact (Option.any_eq_true ..).mpr ⟨p,read,Bool.and_eq_true_iff.mpr ⟨frame,ys⟩⟩
  · exact (Option.any_eq_true ..).mpr ⟨p,read,Bool.and_eq_true_iff.mpr ⟨shift,xs⟩⟩

#print axioms parses
#print axioms frames
#print axioms shifts
#print axioms certified
end Makoto.S1.Raw.Full.Goal.EchoTyped
