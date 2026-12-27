import GateEntryLimit

/-! Bind the entry execution to the same canonical program bytes as
    the checked random loop, including its predicate and builtins. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def verify (bs : List UInt8) : Bool :=
  (Release.decode bs).any fun p => Release.shapeOK p && checkMain p

theorem identify {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f g h sp gp mp, (∀ q, Raw.Represents bs q ↔ q = p) ∧ Typed.Decl p f g sp gp ∧
      Drive.bodyless p = true ∧ Main p f h mp := by
  have read : Release.decode bs = Raw.decodeAll bs := by
    simp only [Release.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [verify,read] at ok
  cases dec : Raw.decodeAll bs with
  | none => simp [dec] at ok
  | some p =>
    simp only [dec,Option.any_some,Bool.and_eq_true] at ok
    obtain ⟨f,g,sp,gp,d,hosts⟩ := Release.shape ok.1
    obtain ⟨h,mp,m⟩ := shape d ok.2
    exact ⟨p,f,g,h,sp,gp,mp,Raw.uniqueAt dec,d,hosts,m⟩

def Success (p : Schema.Program) (f h : Func) (c : Raw.Config Raw.Window) : Prop :=
  ∀ (obs : Obs) (rs : Replies) (x : Int) (a : Host.State) (rest : Replies),
    GateLoop.admitted obs GateLive.inputs GateLoop.initial rs →
    GateLoop.run GateLive.inputs GateLoop.initial rs = .returned x a rest →
    ∀ (w : World) (tail : Machine.Tape obs), 1 ≤ x ∧ x ≤ 255 ∧
      ∃ (tape : Machine.Tape obs) (steps fuel : Nat) (ans : Drive.Output Raw.Window obs),
        let b : Raw.Budget := ⟨steps,3⟩
        let input : Machine.Memory obs := ⟨Calls.boot h 6 blank b,w,tape⟩
        Drive.Feeds p f tape rs tail rest ∧
        drive Raw.machine (Machine.engine obs) p h b fuel c input = .success ans ∧
        Raw.Full.Correct Raw.machine (Machine.engine obs) p h b c input ans ∧
        ans.value = number 0 .U8 ∧ ans.memory.world = GateLive.charge w (rs.length-rest.length) ∧
        ans.memory.tape = tail

theorem sound {bs : List UInt8} (ok : verify bs = true) :
    ∃ p f h c, (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some 6 ∧
      p.fns[5]? = some f ∧ p.fns[6]? = some h ∧ Raw.beginAt Raw.machine p 6 = some c ∧
      Calls.prepare p h [] = some blank ∧ h.ret = .Int .U8 ∧ h.effects = [.Io,.Rand] ∧
      h.mayDiverge = true ∧ h.requires = [] ∧ h.ensures = [] ∧ Every p h c ∧ Success p f h c ∧
      ∀ obs w steps fuel Q, ¬ Machine.WP Raw.machine p h obs ⟨steps,3⟩ fuel c
        (Calls.boot h 6 blank ⟨steps,3⟩) w Q := by
  obtain ⟨p,f,g,h,sp,gp,mp,unique,d,hosts,m⟩ := identify ok
  have init := (opening m 0).1
  rw [← Raw.initial Raw.machine] at init
  obtain ⟨c,start,erase⟩ := Option.map_eq_some_iff.mp init
  refine ⟨p,f,h,c,unique,m.entry,d.main,m.main,start,m.start,m.ret,m.effects,m.diverge,m.pre,m.post,
    every d m hosts start,?_,
    noWindow (every d m hosts start)⟩
  intro obs rs x a rest admitted done w tail
  obtain ⟨lo,hi,_,t,ticks,tape,ds,bound,_,_,_,loop,_,feeds,all⟩ :=
    Drive.returning d hosts admitted done w tail
  obtain ⟨ran,_⟩ := all (bound+ticks+7) 0 (by omega)
  rw [(begins d.toShape _).2.2] at ran
  obtain ⟨out,result,ret,world,last⟩ :=
    run d m hosts loop lo hi ran (by change ticks+7 ≤ bound+ticks+7; omega) rfl rfl
  obtain ⟨ans,did,correct,v,w',r⟩ := window m erase result
  exact ⟨lo,hi,tape,_,_,ans,feeds,did,correct,v.trans ret,w'.trans world,r.trans last⟩

#print axioms sound
end Makoto.S1.GateRaw.Entry
