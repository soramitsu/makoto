import HostProjectedStep

/-! Return through the same activation rules as an ordinary host call.
    The result has the declared type even when a loan is restored. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open StaticBox.Lap.Nested
open StaticBox HostBox
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {site fuel tick fid : Nat} {loc : Schema.Span} {x next : Window}
    {bytes : List UInt8} {code : Block}

theorem returnStep (h : Context p f a st m) (decl : Calls.declared p f = true)
    (found : machine.fetch x = some (⟨k,site,loc⟩,next))
    (room : tick < a.budget.steps) (exit : Across.exit p f st k = true) (fuel : Nat) :
    ∃ ans, drive machine (engine obs a.oracle) p f a.budget (fuel+1)
        (Across.point a.fid x [] [] tick) m = .success ans ∧
      ans.state.ticks = tick+1 ∧ ans.history.length = 1 ∧ Static.Has p false f.ret ans.value := by
  cases k <;> try contradiction
  rename_i arg
  simp only [Across.exit,Bool.and_eq_true,Option.isSome_iff_exists] at exit
  obtain ⟨quiet,_,act⟩ := exit
  obtain ⟨out,v,ret,shape,final,_⟩ := StaticFlow.declaredReturn (m := m.host.calls)
    (root := ⟨f,a.args⟩) rfl h.sized decl h.frame h.standing h.alone
      quiet act m.host.world m.host.tape
  let result := Across.put m 0 m.stock out
  have returns : HostReserve.perform a.oracle p m (.Return arg) =
      .ok {data := result,result := some v} := by
    change HostBox.ordinary _ (Machine.perform p
      ⟨m.host.calls,m.host.world,m.host.tape⟩ (.Return arg)) = _
    rw [ret]
    rfl
  have value : Static.Has p false f.ret v := by
    have fn : p.fns[m.host.calls.live.fid]? = some f := h.standing.fn
    simp only [Calls.finish,Machine.put,fn,Bool.and_eq_true] at final
    exact Static.fitsHas final.2.1
  have last := StaticBox.lastStep (c := Across.point a.fid x [] [] tick)
    (k := []) (b := a.budget) rfl found room rfl returns shape final f fuel
  exact ⟨_,extendsDrive last,rfl,rfl,value⟩

theorem badStep (found : machine.fetch x = some (⟨k,site,loc⟩,next))
    (room : tick < a.budget.steps) (bad : perform a.oracle p m k = .error .bounds)
    (f : Func) (fuel : Nat) :
    drive machine (engine obs a.oracle) p f a.budget (fuel+1)
      (Across.point a.fid x [] [] tick) m = .rejected .bounds site (tick+1) := by
  let c := Across.point a.fid x [] [] tick
  have unpaid : spent machine a.budget c = false := by
    simp [spent,c,Across.point,found,Nat.not_le.mpr room]
  have event : effectAt machine (engine obs a.oracle) p f m c.live.stack = .error .bounds := by
    simp only [c,Across.point,effectAt,found]
    exact bad
  change drive machine (engine obs a.oracle) p f a.budget (fuel+1) c m = _
  rw [drive]
  simp only [unpaid,Bool.false_eq_true,if_false,event]
  simp [Full.place,c,Across.point,found]

#print axioms returnStep
#print axioms badStep
end Makoto.S1.HostReserve.Projected
