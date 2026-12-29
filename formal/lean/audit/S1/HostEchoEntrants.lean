import HostEchoBoundary
import HostEchoSendInput
import EchoShiftInput

/-! Supply an actual inhabitant of the entry conditions for each body
    counted as ordinary. In particular, both statistics calls receive
    an ordered pair, independently of the meaning of a coercion. -/
namespace Makoto.S1.HostReserve.VC.Package.Echo.Entrants
open Schema Raw.Full Raw.Full.Goal HostLive.StaticFlow
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6144

def args : Nat → List Raw.Full.Value
  | 5 => EchoSend.args 1 (List.replicate 4096 0) 1
  | 6 => EchoShiftInput.args [1,2] 1 2
  | 13 | 16 => [EchoLock.stats 3 2,number 4 .U64,number 5 .U64]
  | 17 => [EchoParse.input []]
  | 20 => [EchoParse.input [],number 1 .Usize]
  | _ => []

def typed (p : Schema.Program) (f : Func) (vs : List Raw.Full.Value) (k : Nat) : Bool :=
  match vs[k]?,f.locals[k]? with
  | some v,some d => fits p false 64 d.ty v &&
    (match d.ty with | .Slice _ => v.children.isEmpty | _ => true)
  | _,_ => false

def ordinaryInput (p : Schema.Program) (f : Func) (vs : List Raw.Full.Value) : Bool :=
  vs.length == f.params.length && (List.range vs.length).all (typed p f vs) &&
    vs.all (·.live) && decide (vs.flatMap Raw.Full.Value.owners).Nodup &&
    f.requires.all (fun c => Goal.Package.Counter.invariant EchoLock.layout 2 c.prop)

def test (p : Schema.Program) (i : Nat) : Bool :=
  p.fns[i]?.any fun f => f.body.isSome &&
    if i = 5 then EchoSend.check p f else
    if i = 6 then EchoShiftInput.check p f else ordinaryInput p f (args i)

def check (p : Schema.Program) : Bool :=
  (StatsRefinement.recognize p 2).any (fun d => decide (d = EchoLock.layout)) &&
  ordinary.all (test p)

variable {p : Schema.Program} {i : Nat} {f : Func} {vs : List Raw.Full.Value} [Meaning]

open Goal.Package.Counter in
private theorem refinement {w : Goal.View} {e : Spec}
    (ok : Goal.Package.Counter.invariant EchoLock.layout 2 e = true) : (mean p w e).yes := by
  have part {j : Nat} {q : Spec} (test : throughBase EchoLock.layout 2 j q = true) :
      mean p w q = .unit := by
    unfold throughBase at test
    split at test <;> try contradiction
    simp [mean,Image.unit]
  unfold Goal.Package.Counter.invariant at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rw [mean,part a,part b]
  simp [meanBinary,intOp,Image.yes,compared]

theorem admissible (ok : ordinaryInput p f vs = true) :
    Static.Admissible p f vs ∧ Requires p f vs := by
  simp only [ordinaryInput,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨count,each⟩,live⟩,fresh⟩,pre⟩ := ok
  refine ⟨⟨count,?_,live,fresh⟩,?_,fun c mem => refinement (pre c mem)⟩
  · intro i v d at' found
    have fits := each i (List.getElem?_eq_some_iff.mp at').choose
    simp only [typed,at',found,Bool.and_eq_true] at fits
    exact fits.1
  · intro i v d ty at' found eq
    have fits := each i (List.getElem?_eq_some_iff.mp at').choose
    simp only [typed,at',found,eq,Bool.and_eq_true,List.isEmpty_iff] at fits
    simp [fits.2]

theorem sample (ok : test p i = true) :
    ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧
      Static.Admissible p f (args i) ∧ Requires p f (args i) := by
  simp only [test,Option.any_eq_true,Bool.and_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨f,fn,⟨code,body⟩,ready⟩ := ok
  refine ⟨f,code,fn,body,?_⟩
  split at ready
  · subst i
    have bytes (n : Nat) : EchoParse.Bytes (List.replicate n 0) := by
      intro j lo hi
      simp [Makoto.Seq.len] at hi
      have small : j.toNat < (List.replicate n (0:Int)).length := by simp; omega
      simp [Makoto.Seq.get,lo,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem small]
    exact EchoSend.ready (conn := 1) (k := 1) ready (by decide) (bytes 4096) List.length_replicate (by decide)
  · split at ready
    · subst i
      have bytes : EchoParse.Bytes [1,2] := by
        intro j lo hi
        simp [Makoto.Seq.len] at hi
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl|rfl <;> decide
      exact EchoShiftInput.ready ready bytes (by decide) (by decide) (by decide)
    · exact admissible ready

omit [Meaning] in
theorem counters (ok : check p = true) : StatsRefinement.Valid p 2 (EchoLock.stats 3 2) := by
  obtain ⟨decl,_⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Option.any_eq_true,decide_eq_true_eq] at decl
  obtain ⟨_,decl,rfl⟩ := decl
  exact (StatsRefinement.pair_iff (r := 3) (s := 2) decl).mpr (by decide)

theorem concrete (base : Boundary p) (ok : check p = true) (inside : i ∈ ordinary) :
    ∃ f code, p.fns[i]? = some f ∧ f.body = some code ∧
      Static.Admissible p f (args i) ∧ Requires p f (args i) ∧
      ∀ next, slot goals p next i ∧ slot Bound.verified p next i := by
  obtain ⟨g,body,fn,code,good,pre⟩ := sample (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp ok).2 _ inside)
  exact ⟨g,body,fn,code,good,pre,fun next => base.executed next i inside⟩

#print axioms counters
#print axioms concrete
end Makoto.S1.HostReserve.VC.Package.Echo.Entrants
