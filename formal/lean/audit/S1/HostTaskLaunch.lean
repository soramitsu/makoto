import HostTaskFork

/-! Decode the spawn, two result switches, join and fallback. Execute
    the selected zero-argument closure. The policy must hold on all
    of its allocation outcomes, without any limit refusals. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork
open Schema Raw.Full HostLive HostBox
open Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {obs : Obs} {p : Schema.Program} {a : Input} {fallback : Nat} {test : Nat → Prop}

variable {bs : List UInt8} {testB : Nat → Bool} {i : Nat}

def accepted (test : Nat → Bool) : VC.Policy := fun _ _ _ _ v => (read v).any test

def request (i : Nat) (b : Raw.Budget) (n : Nat) : Input :=
  ⟨i,[],b,n,0,Effects.World.finite [],Calls.noInput⟩

def signature (f : Func) : Bool :=
  f.params.isEmpty && f.requires.isEmpty && f.body.isSome && f.intrinsic.isNone &&
    decide (f.ret = .Int .U64) && f.effects.all fun e => e == .Alloc

def check (p : Schema.Program) (obs : Obs) (b : Raw.Budget) (n : Nat) (test : Nat → Bool) : Bool :=
  match TaskProgram.launch p with
  | none => false
  | some (i,_) =>
    (p.fns[i]?).any signature && program p (request i b n) obs false (accepted test)

def verify (bs : List UInt8) (obs : Obs) (b : Raw.Budget) (n : Nat) (test : Nat → Bool) :=
  (GateRaw.Release.decode bs).any fun p => check p obs b n test

theorem child (run : program p a obs false (accepted testB) = true) :
    valid p a obs (fun z => testB z = true) := by
  have raw : conditions p a obs false (fun p f => VC.holds (accepted testB p f)) := by
    simp only [program,Bool.and_eq_true,decide_eq_true_eq] at run
    refine ⟨run.1,?_⟩
    have ok := run.2
    split at ok <;> try contradiction
    rename_i f z idx first
    split at ok <;> try contradiction
    rename_i store prepared
    exact ⟨f,z,store,idx,first,prepared,VC.checked ok⟩
  apply functionIff.mpr
  apply Package.weaken _ (functionIff.mp raw)
  intro g c s v ok
  exact (Option.any_eq_true ..).mp ok

variable [DecidableEq (Payload obs)] {b : Raw.Budget} {n : Nat}

theorem fromBytes (ok : verify bs obs b n testB = true) :
    ∃ p i fallback f, (∀ q, Raw.Represents bs q ↔ q = p) ∧
      TaskProgram.launch p = some (i,fallback) ∧ p.fns[i]? = some f ∧ signature f = true ∧
      let D := driver (request i b n) fallback obs
      let S := invariant fallback (fun z => testB z = true) obs
      Correct p D S 0 .start ∧
      Tasks.Bound.finishes (machine p D) (S.result 0) (n+7) (Tasks.initial 0 (.task .start)) := by
  obtain ⟨p,dec,run⟩ := (Option.any_eq_true ..).mp ok
  have canonical : Raw.decodeAll bs = some p := by
    simpa only [GateRaw.Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using dec
  unfold check at run
  split at run <;> try contradiction
  rename_i i fallback launch
  obtain ⟨found,verified⟩ := Bool.and_eq_true_iff.mp run
  obtain ⟨f,idx,sig⟩ := (Option.any_eq_true ..).mp found
  exact ⟨p,i,fallback,f,Raw.uniqueAt canonical,launch,idx,sig,total (child verified)⟩

theorem result {v : Payload obs}
    (run : valid p a obs test)
    (path : Tasks.Reachable (machine p (driver a fallback obs))
      (Tasks.initial 0 (.task .start)) (.exit v)) :
    ∃ z, v = .value z ∧ (z = fallback ∨ test z) := by
  have ok := ((total (fallback := fallback) run).1 _ path).1
  cases v with
  | offer => contradiction
  | value z =>
    refine ⟨z,rfl,?_⟩
    exact Or.imp_left And.right (show true = true ∧ z = fallback ∨ test z from ok)

#print axioms result
#print axioms fromBytes
end Makoto.S1.HostReserve.VC.Scheduled.Fork
