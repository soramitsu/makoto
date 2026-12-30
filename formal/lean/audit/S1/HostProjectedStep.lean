import HostProjectedScan

/-! A checked interior instruction has a precise dynamic result.
    The only possible fault with enough stock is a real bounds error.
    Every successful step consumes exactly one tick. -/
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

def BadIndex (m : HostBox.Memory obs) (op : StmtKind) : Prop :=
  ∃ dst o q, op = .BoundsCheck dst o q ∧ OutOfRange m.host.calls.live.store o q

theorem Context.act (h : Context p f a st m) (decl : Calls.declared p f = true)
    (stock : 0 < m.stock.length) (ok : advance p f st k = some u)
    (site : Nat) (loc : Schema.Span) :
    BadIndex m k ∧ perform a.oracle p m k = .error .bounds ∨
    ∃ z, perform a.oracle p m k = .ok {data := z} ∧ Context p f a u z ∧
      Raw.plan p {} ⟨k,site,loc⟩ = .next := by
  have closed := (Calls.declaredParts decl).2.1
  unfold advance at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨_,quiet,valid⟩ := ok
    rcases indexStep h.names h.frame closed valid quiet a.oracle with
      ⟨bad,fail⟩|⟨t,run,fixed,frame,names⟩
    · exact .inl ⟨⟨_,_,_,rfl,bad⟩,fail⟩
    exact .inr ⟨_,run,h.updated rfl fixed frame names,rfl⟩
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,projected,⟨r,w⟩,pass,rfl⟩ := ok
    obtain ⟨_,_,supply⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos stock)
    obtain ⟨_,_,_,z,run,post⟩ := progress pass projected closed h.frame h.names supply a.oracle
    have host := leavesHost (a := a) projected (checked pass).marked.1 run
    exact .inr ⟨z,run,h.updated host post.fixed post.frame post.named,(checked pass).nextOp site loc⟩
  obtain ⟨_,run,fixed,frame,names,plan⟩ := Field.effect (site := site) (loc := loc)
    h.names h.frame closed ok a.oracle
  exact .inr ⟨_,extendsSuccess run,h.updated rfl fixed frame names,plan⟩

theorem resume (after : Context p f a u z)
    (found : machine.fetch x = some (⟨k,site,loc⟩,next))
    (room : tick < a.budget.steps)
    (ok : perform a.oracle p m k = .ok {data := z})
    (plan : Raw.plan p {} ⟨k,site,loc⟩ = .next) (fid fuel : Nat) :
    let c := Across.point fid x [] [] tick
    let d := Across.point fid next [] [] (tick+1)
    let e := engine obs a.oracle
    m.stock.length ≤ z.stock.length + 1 ∧
    Go machine e p f a.budget c m {data := z} ∧
    (Raw.step machine p a.budget {} c).state = d ∧
    drive machine e p f a.budget (fuel+1) c m =
      (drive machine e p f a.budget fuel d z).before {data := z} := by
  intro c d e
  have top : c.live.stack = .block x :: [] := rfl
  have event : Raw.step machine p a.budget {} c = ⟨.next,.running,d⟩ := by
    rw [Static.fetched' top found room rfl,plan]
    rfl
  have effect : effectAt machine e p f m c.live.stack =
      .ok {data := z} := by rw [top,effectAt,found]; exact ok
  have shape : e.shape p f z = true := after.frame.shape
  have go : Go machine e p f a.budget c m {data := z} :=
    ⟨effect,shape,congrArg (·.status) event,rfl⟩
  refine ⟨budget (Live.more go (.here _ _)),go,congrArg (·.state) event,?_⟩
  have unpaid : spent machine a.budget c = false := by
    change c.ticks < a.budget.steps at room
    simp [spent,top,found,Nat.not_le.mpr room]
  rw [drive]
  simp only [unpaid,Bool.false_eq_true,if_false,effect,shape,if_true,event]

#print axioms Context.act
#print axioms resume
end Makoto.S1.HostReserve.Projected
