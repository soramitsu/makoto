import HostPrefixSpec

/-! The same program supplies the executable instructions, parameter modes,
    host declaration, constant, precondition and all four postconditions.
    The host observation is fixed for an execution but otherwise arbitrary. -/
namespace Makoto.S1.HostPrefix.Specification
open Schema Raw.Full HostLive HostBuffers
set_option autoImplicit false
set_option maxHeartbeats 2000000

def check (p : Schema.Program) : Bool :=
  HostPrefix.accepts p && p.fns[7]?.any declares

def checkBytes (bs : List UInt8) : Bool := (read bs).any check

theorem recognize {bs : List UInt8} (yes : checkBytes bs = true) :
    ∃ p f g, (∀ q, Raw.Represents bs q ↔ q = p) ∧ Signature p f g ∧ declares f = true := by
  rw [checkBytes,canonical] at yes
  cases decoded : Raw.decodeAll bs with
  | none => simp [decoded] at yes
  | some p =>
    rw [decoded] at yes
    change check p = true at yes
    rw [check,Bool.and_eq_true] at yes
    obtain ⟨accepted,decl⟩ := yes
    obtain ⟨f,g,shape⟩ := acceptsIff.mp accepted
    rw [shape.caller] at decl
    exact ⟨p,f,g,Raw.uniqueAt decoded,shape,decl⟩

def Correct (p : Schema.Program) (f : Func) : Prop :=
  ∀ key message domain out, Legal key message domain out →
    holds f.requires ⟨integers message,integers out,integers out,0⟩ →
    ∀ (obs : Machine.Obs) (w : Effects.World) (rs : Machine.Tape obs),
    ∃ c ans, Raw.beginAt Raw.machine p 7 = some c ∧
      run p (values key message domain out) w rs = some (.success ans) ∧
      Raw.Full.Correct Raw.machine (Machine.engine obs) p f budget c
        ⟨frame key message domain out budget,w,rs⟩ ans ∧
      ans.memory.world = w ∧
      ∃ bytes z, ans.memory.calls = updated key message domain bytes z ∧
        ans.value = number z .I64 ∧ bytes.length = out.length ∧
        holds f.ensures ⟨integers message,integers out,integers bytes,z⟩

theorem actual {p : Schema.Program} {f g : Func} (h : Signature p f g) (decl : declares f = true) :
    Correct p f := by
  intro key message domain out ok _ obs w rs
  obtain ⟨c,ans,start,ran,⟨_,world,bytes,z,mem,returned,promise⟩,good⟩ := window h ok w rs
  refine ⟨c,ans,start,ran,good,world,bytes,z,mem,returned,?_,keeps decl promise⟩
  have same := promise.same
  simp only [Seq.len,integers,List.length_map] at same
  omega

theorem sound {bs : List UInt8} (yes : checkBytes bs = true) :
    ∃ p f, (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[7]? = some f ∧
      (∀ s, holds f.requires s ↔ 3 ≤ Seq.len s.message) ∧ Correct p f := by
  obtain ⟨p,f,g,unique,h,decl⟩ := recognize yes
  exact ⟨p,f,unique,h.caller,needs decl,actual h decl⟩

end Makoto.S1.HostPrefix.Specification
