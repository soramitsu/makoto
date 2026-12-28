import GateDriveBudget

/-! Every fixed driver fuel and step budget fails on some finite prefix
    of valid zero replies. No assumption about the next choice is needed. -/
namespace Makoto.S1.GateRaw.Drive
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {p : Schema.Program} {f g : Func} {sp gp : Spans} {obs : Obs}
  {c d : Node} {v : Answer}

def Descent (p : Schema.Program) (f : Func) (obs : Obs) (c d : Node) : Prop :=
  ∀ tail : Machine.Tape obs, ∃ tape, Feeds p f tape c.stream tail d.stream ∧
    ∀ b n, Completes p f b n c.control (memory c tape) →
      ∃ fuel, fuel + c.stream.length ≤ n + d.stream.length ∧
        Completes p f b fuel d.control (memory d tail)

/-- Each consumed reply requires at least one driver step. Count the
    checked host steps without assuming that the actual budget permits
    them. Rejection at an earlier guard is already a non-success. -/
theorem descent (main : p.fns[5]? = some f) (hosts : bodyless p = true)
    (walk : Typed.Walk p f obs c d v) (waiting : v = none) : Descent p f obs c d := by
  induction walk with
  | idle =>
    intro tail
    exact ⟨tail,.nil _ _,fun b n ok => ⟨n,Nat.le_refl _,ok⟩⟩
  | @ordinary c d s t adv result w rs act typed ctrl =>
    subst result
    intro tail
    refine ⟨tail,.nil _ _,fun b n ok => ?_⟩
    obtain ⟨fuel,rfl,last⟩ := shorter (liftOrdinary hosts act tail) ctrl ok
    exact ⟨fuel,Nat.add_le_add_right (Nat.le_succ _) _,last⟩
  | @host span code stack ticks s t w u r rs d act typed ctrl =>
    intro tail
    obtain ⟨tape,site,checked,first,rest,did⟩ := liftHost main act tail
    refine ⟨tape,.cons checked first (by rw [rest]; exact .nil _ _),fun b n ok => ?_⟩
    have event : effectAt Raw.source (Machine.engine obs) p f ⟨frame s,w,tape⟩
        (control (.block (⟨GateLive.kind,2,span⟩ :: code) :: stack) ticks).live.stack =
          .ok ⟨⟨frame t,u,tail⟩,{},none⟩ := did
    obtain ⟨fuel,rfl,last⟩ := shorter event ctrl ok
    refine ⟨fuel,?_,last⟩
    change fuel + (r :: rs).length ≤ fuel+1 + rs.length
    simp [Nat.add_assoc,Nat.add_comm 1]
  | thenDo _ _ left right =>
    intro tail
    obtain ⟨mid,suffix,last⟩ := right waiting tail
    obtain ⟨tape,front,first⟩ := left rfl mid
    refine ⟨tape,front.trans suffix,fun b n ok => ?_⟩
    obtain ⟨k,small,next⟩ := first b n ok
    obtain ⟨fuel,short,done⟩ := last b k next
    exact ⟨fuel,by omega,done⟩

theorem zeroCounterexample (h : Typed.Decl p f g sp gp) (hosts : bodyless p = true)
    (w : World) (tail : Machine.Tape obs) (n : Nat) :
    ∃ tape : Machine.Tape obs, Feeds p f tape (List.replicate n GateLoop.zeroReply) tail [] ∧
      ∀ b : Raw.Budget, ¬ Completes p f b n (entry sp) ⟨frame initial,w,tape⟩ := by
  obtain ⟨allowed,wait⟩ := GateLoop.zeros obs GateLive.inputs n
  have execution := Typed.draw h allowed w
  dsimp only at execution
  rw [wait] at execution
  obtain ⟨_,_,_,_,_,_,_,walk,_⟩ := execution
  obtain ⟨tape,feeds,short⟩ := descent h.main hosts walk rfl tail
  refine ⟨tape,feeds,fun budget ok => ?_⟩
  obtain ⟨fuel,lt,done⟩ := short budget n ok
  change fuel + (List.replicate n GateLoop.zeroReply).length ≤ n + ([] : List Host.Reply).length at lt
  simp at lt
  have zero : fuel = 0 := by omega
  subst fuel
  exact done

/-- This uses exactly frame initial, i.e. the call engine's boot at depth
    two. The fuel and the separate control budget remain arbitrary. -/
theorem noWP (h : Typed.Decl p f g sp gp) (hosts : bodyless p = true)
    (obs : Obs) (w : World) (b : Raw.Budget) (n : Nat) (Q : Machine.Goal Raw.Block) :
    ¬ Machine.WP Raw.source p f obs b n (entry sp) (frame initial) w Q := by
  obtain ⟨tail⟩ := Machine.possible obs
  obtain ⟨tape,_,bad⟩ := zeroCounterexample h hosts w tail n
  intro wp
  apply bad b
  specialize wp tape
  unfold Completes
  cases ran : drive Raw.source (Machine.engine obs) p f b n (entry sp) ⟨frame initial,w,tape⟩ with
  | rejected => rw [ran] at wp; contradiction
  | success => trivial

theorem noWindowWP {cur : Raw.Config Raw.Window} (h : Typed.Decl p f g sp gp)
    (hosts : bodyless p = true) (start : Raw.beginAt Raw.machine p 5 = some cur)
    (obs : Obs) (w : World) (steps n : Nat) (Q : Machine.Goal Raw.Window) :
    ¬ Machine.WP Raw.machine p f obs ⟨steps,2⟩ n cur (Calls.boot f 5 initial ⟨steps,2⟩) w Q := by
  obtain ⟨tail⟩ := Machine.possible obs
  obtain ⟨tape,_,bad⟩ := zeroCounterexample h hosts w tail n
  obtain ⟨source,_,boot⟩ := begins h.toShape steps
  rw [← Raw.initial Raw.machine,start,Option.map_some,Option.some.injEq] at source
  rw [boot]
  intro wp
  specialize wp tape
  apply bad ⟨steps,2⟩
  unfold Completes
  rw [← source,← simulates]
  cases ran : drive Raw.machine (Machine.engine obs) p f ⟨steps,2⟩ n cur ⟨frame initial,w,tape⟩ with
  | rejected => rw [ran] at wp; contradiction
  | success => trivial

#print axioms noWP
#print axioms noWindowWP
end Makoto.S1.GateRaw.Drive
