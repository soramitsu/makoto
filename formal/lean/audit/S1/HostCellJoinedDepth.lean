import HostCellJoinedExact

/-! Compute the shortest successful search depth without comparing
    tapes or other functions for equality. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {tape : Race.Tape}
    {s : Chain} {r : Table} {x : State} {n : Nat} {bs : List UInt8}
    {c : Ctrl} {m : World} {q : Start} {t : Store}

theorem seekMore {k : Nat} (hit : seek p f n c m = some q) (le : n ≤ k) :
    seek p f k c m = some q := by
  induction n generalizing k c m with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [seek] at hit ⊢
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit ⊢
      obtain ⟨_,yes,path⟩ := hit
      refine ⟨(),yes,?_⟩
      split at path <;> try contradiction
      · exact path
      · simp only [Option.bind_eq_some_iff] at path ⊢
        obtain ⟨u,go,tail⟩ := path
        exact ⟨u,go,ih tail (by omega)⟩

def tight (p : Schema.Program) (n : Nat) : Bool :=
  match p.fns[10]?, Raw.beginAt Raw.machine p 10 with
  | some f,some c =>
    (Calls.prepare p f []).any fun t =>
      let m := HostBox.start HostReserve.VC.Package.Echo.Parent.request f t
      (seek p f (n+1) c m).isSome && (seek p f n c m).isNone
  | _,_ => false

theorem assembled (dec : Decision.inspect bs = some (p,s)) : Mutex.join p = some s := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨_,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound dec
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  exact (Accept.scheduled (o := grant) input fn rfl rfl).approach.joined

theorem timed (dec : Decision.inspect bs = some (p,s)) (len : tight p 31 = true)
    (slot : p.fns[10]? = some f) (start : Raw.beginAt Raw.machine p 10 = some c)
    (frame : Calls.prepare p f [] = some t) :
    Fixed (Step p f o tape) 32 (entry f c t) (.jobs (.running s.firstPool)) := by
  have found := (Mutex.joined (assembled dec)).first.read
  simp only [locate,slot,start,frame,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at found
  obtain ⟨q,hit,_,_,rfl⟩ := found
  simp only [tight,slot,start,frame,Option.any_some,Bool.and_eq_true,Option.isSome_iff_exists,
    Option.isNone_iff_eq_none] at len
  obtain ⟨⟨_,run⟩,short⟩ := len
  cases Option.some.inj ((seekMore run (by decide : 32 ≤ 64)).symm.trans hit)
  exact exactSwitch run short

#print axioms timed

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
