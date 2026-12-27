import HostConditionFunction
import GateEntryResult
import HostPrefixProof

/-! The two policies have different consequences on released programs.
    Gate's retry loop is safe but has no uniform return bound. The
    Crypto prefix wrapper must meet its decoded contract in two steps. -/
namespace Makoto.S1.HostLive.Machine.VC
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind}
  {m : Calls.State} {a : Site} {w u : Effects.World} {b : Raw.Budget} {n : Nat}
  {cur : Raw.Cursor C} {c : Raw.Config C} {Q : Machine.Goal C} {limit : Bool}

variable {bs : List UInt8}

private theorem canonical {p : Schema.Program} (unique : ∀ q, Raw.Represents bs q ↔ q = p)
    (read : (Raw.decodeAll bs).isSome = true) : Raw.decodeAll bs = some p := by
  obtain ⟨q,dec⟩ := Option.isSome_iff_exists.mp read
  rw [(unique q).mp (Raw.represents dec)] at dec
  exact dec

def gatePost (before : Effects.World) : Contract := fun _ _ _ _ after v =>
  v = number 0 .U8 ∧ ∃ n, 0 < n ∧ after = GateLive.charge before n

theorem gate (ok : GateRaw.Entry.verify bs = true) (obs : Obs) (w : Effects.World) (steps fuel : Nat) :
    fromBytes bs 6 [] Calls.noInput obs w ⟨steps,3⟩ fuel true (gatePost w) ∧
    ∀ post, ¬ fromBytes bs 6 [] Calls.noInput obs w ⟨steps,3⟩ fuel false post := by
  obtain ⟨p,f,h,c,unique,_,_,idx,start,pre,_,_,_,_,_,every,_,noBound⟩ := GateRaw.Entry.sound ok
  have dec : Raw.decodeAll bs = some p := by
    apply canonical unique
    have read : GateRaw.Release.decode bs = Raw.decodeAll bs := by
      simp only [GateRaw.Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
    rw [GateRaw.Entry.verify,read] at ok
    cases eq : Raw.decodeAll bs <;> simp_all only [Option.isSome_some,Option.any_none,Bool.false_eq_true]
  have init : initial p 6 [] = some (h,c,GateRaw.Entry.blank) := by
    simp [initial,idx,start,pre]
  constructor
  · refine ⟨p,dec,show 0 < 3 by decide,?_⟩
    rw [init]
    apply equivalent.mpr
    intro rs
    have safe := every obs w rs steps fuel
    dsimp only at safe
    cases ran : drive Raw.machine (engine obs) p h ⟨steps,3⟩ fuel c
        ⟨Calls.boot h 6 GateRaw.Entry.blank ⟨steps,3⟩,w,rs⟩ with
    | rejected => rw [ran] at safe; exact ⟨safe,rfl⟩
    | success ans =>
      rw [ran] at safe
      obtain ⟨_,ret,used,x,last,_,_,done,_,_,_,world,_⟩ := safe
      have pos : 0 < used.length := by cases used with
        | nil => contradiction
        | cons => simp
      exact ⟨ret,_,pos,world⟩
  · rintro post ⟨q,read,_,gen⟩
    rw [dec] at read
    cases read
    rw [init] at gen
    exact noBound obs w steps fuel _ (bounded.mp gen)

open HostPrefix HostPrefix.Specification HostBuffers

def prefixPost (key message domain out : Host.Bytes) (w : Effects.World) : Contract :=
  fun _ h _ m u v => u = w ∧ ∃ bytes z, m = updated key message domain bytes z ∧
    v = number z .I64 ∧ bytes.length = out.length ∧
    holds h.ensures ⟨integers message,integers out,integers bytes,z⟩

theorem prefixCall (ok : Specification.checkBytes bs = true)
    {key message domain out : Host.Bytes} (legal : Legal key message domain out)
    (enough : 3 ≤ Seq.len (integers message))
    (obs : Obs) (w : Effects.World) :
    fromBytes bs 7 (values key message domain out) Calls.noInput obs w budget 2 false
      (prefixPost key message domain out w) := by
  obtain ⟨p,f,g,unique,h,decl⟩ := recognize ok
  have dec : Raw.decodeAll bs = some p := by
    apply canonical unique
    rw [Specification.checkBytes,HostPrefix.canonical] at ok
    cases eq : Raw.decodeAll bs <;> simp_all only [Option.isSome_some,Option.any_none,Bool.false_eq_true]
  refine ⟨p,dec,functionIff.mpr ⟨by decide,f,_,_,h.caller,HostPrefix.beginAt h Raw.machine,
    HostPrefix.entry h legal,?_⟩⟩
  intro tape
  have pre := (needs decl ⟨integers message,integers out,integers out,0⟩).mpr enough
  obtain ⟨c,ans,start,ran,correct,world,post⟩ := actual h decl key message domain out legal pre obs w tape
  rw [HostPrefix.beginAt h Raw.machine] at start
  cases start
  simp only [HostPrefix.run,h.caller,HostPrefix.entry h legal,HostPrefix.beginAt h Raw.machine,
    Option.bind_eq_bind,Option.bind_some,HostPrefix.boot h,shaped h legal] at ran
  dsimp only
  rw [HostPrefix.boot h]
  have result := Option.some.inj ran
  rw [result]
  exact ⟨correct,world,post⟩

#print axioms gate
#print axioms prefixCall
end Makoto.S1.HostLive.Machine.VC
