import GateBytes

/-! Bind the initial activation and the driver for draw to the same
    decoded bytes. The finite-return result and lack of a uniform bound
    hold for the same selected function. -/
namespace Makoto.S1.GateRaw.Release
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000

def decode (bs : List UInt8) : Option Schema.Program := do
  let j ← Raw.jsonAt (bs.length+1) bs
  guard (Windows.CoreBytes.encode (bs.length+1) j = some (Raw.packQuick bs))
  Schema.decode j

def verify (bs : List UInt8) : Bool := (decode bs).any shapeOK

theorem identify {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f g sp gp, (∀ q, Raw.Represents bs q ↔ q = p) ∧ Typed.Decl p f g sp gp ∧
      Drive.bodyless p = true := by
  have exactRead : decode bs = Raw.decodeAll bs := by
    simp only [decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [verify,exactRead] at ok
  cases read : Raw.decodeAll bs with
  | none => simp [read] at ok
  | some p =>
    rw [read] at ok
    obtain ⟨f,g,sp,gp,checked,hosts⟩ := shape (p := p) ok
    exact ⟨p,f,g,sp,gp,Raw.uniqueAt read,checked,hosts⟩

def MayReturn (p : Schema.Program) (f : Func) (c : Raw.Config Raw.Window) : Prop :=
  ∀ (obs : Obs) (rs : Replies) (x : Int) (a : Host.State) (rest : Replies),
    GateLoop.admitted obs GateLive.inputs GateLoop.initial rs →
    GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x a rest →
    ∀ (w : World) (tail : Machine.Tape obs), 1 ≤ x ∧ x ≤ 255 ∧
      ∃ (tape : Machine.Tape obs) (steps fuel : Nat) (ans : Raw.Full.Answer Raw.Window (Machine.Memory obs) Raw.Full.Value),
        let b : Raw.Budget := ⟨steps,2⟩
        let m : Machine.Memory obs := ⟨Calls.boot f 5 initial b,w,tape⟩
        Drive.Feeds p f tape rs tail rest ∧
        drive Raw.machine (Machine.engine obs) p f b fuel c m = .success ans ∧
        Raw.Full.Correct Raw.machine (Machine.engine obs) p f b c m ans ∧
        ans.value = number x .U8 ∧ ans.memory.world = GateLive.charge w (rs.length-rest.length) ∧
        ans.memory.tape = tail

theorem sound {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f c, (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.fns[5]? = some f ∧
    Raw.beginAt Raw.machine p 5 = some c ∧ Calls.prepare p f [] = some initial ∧
    MayReturn p f c ∧
    ∀ obs w steps fuel Q, ¬ Machine.WP Raw.machine p f obs ⟨steps,2⟩ fuel c
      (Calls.boot f 5 initial ⟨steps,2⟩) w Q := by
  obtain ⟨p,f,g,sp,gp,unique,decl,hosts⟩ := identify ok
  have init := (begins decl.toShape 0).1
  rw [← Raw.initial Raw.machine] at init
  obtain ⟨c,start,_⟩ := Option.map_eq_some_iff.mp init
  refine ⟨p,f,c,unique,decl.main,start,decl.start,?_,Drive.noWindowWP decl hosts start⟩
  intro obs rs x a rest admitted done w tail
  obtain ⟨lo,hi,c',t,ticks,rs',ds,bound,same,_,_,_,_,feeds,all⟩ :=
    Drive.returning decl hosts admitted done w tail
  rw [start] at same
  cases same
  obtain ⟨_,last,_,ran,correct⟩ := all bound 0 (Nat.le_refl _)
  exact ⟨lo,hi,rs',bound,ds.length+0,_,feeds,ran,correct,rfl,rfl,rfl⟩

end Makoto.S1.GateRaw.Release
