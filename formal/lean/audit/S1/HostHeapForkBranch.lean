import HostHeapForkControl

/-! The two arms can have different costs and leave different live locals.
    Give subsequent code only the intersection of the static facts and
    budget for the larger alternative in each dimension. -/
namespace Makoto.S1.HostReserve.StaticBox.Fork
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v z : Static.St} {op : StmtKind}
    {site : Nat} {loc : Span} {a h : Cost}

def Choices (p : Schema.Program) (f : Func) (st : Static.St) (op : StmtKind)
    (z : Static.St) (a : Cost) :=
  ∀ {obs : Obs} {s : Memory obs},
    Static.Closed p f → StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls →
    ∀ (o : Oracle) (site : Nat) (loc : Span),
    ∃ out adv arm mid post cost,
      HostReserve.perform o p s op =
        .ok {data := put s 0 s.stock out,advice := adv} ∧
      Raw.plan p adv ⟨op,site,loc⟩ = .enter arm ∧ adv.moreTasks = false ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) mid (Machine.put s.host.calls out) ∧
      Runs p f mid arm post cost ∧ Static.Sub p f post z ∧
      cost.ticks+1 ≤ a.ticks ∧ cost.extra ≤ a.extra ∧ cost.draws ≤ a.draws

theorem branch (ok : Choices p f st op z a) : Runs p f st [⟨op,site,loc⟩] z a := by
  intro obs s b fid x k saved tick rest decl standing live sync pos time depth stock o root
  obtain ⟨y,found,after⟩ := Series.head pos
  obtain ⟨out,adv,arm,mid,post,cost,ran,plan,solo,fixed,frame,run,sub,room,cap,limit⟩ :=
    ok (s := s) (Calls.declaredParts decl).2.1 live o site loc
  let state := put s 0 s.stock out
  let c := point fid (machine.start arm) (.block y::k) saved (tick+1)
  have begin : path p root b o 1 (point fid x k saved tick) s c state :=
    push found ran frame.shape plan solo (by omega)
  have active : Calls.Stands p f state.host.calls.live := ⟨standing.fn,standing.views,standing.back⟩
  have aligned : Calls.Synced b c state.host.calls := ⟨sync.1,sync.2.1,sync.2.2.1,sync.2.2.2⟩
  obtain ⟨endPc,ids,t,r,d,m,endAt,rt,rd,rm,enough,more,typed,trace⟩ :=
    run (s := state) (fid := fid) (x := machine.start arm) (k := .block y::k) (saved := saved)
      (tick := tick+1) (rest := []) decl active frame aligned
      (by rw [List.append_nil];exact machine.init _) (by omega) (by omega)
      (by change cost.draws ≤ s.stock.length; omega) o root
  have leave : path p root b o 1 (point fid endPc (.block y::k) saved (tick+1+r))
      (put state d ids t) (point fid y k saved (tick+1+r)) (put state d ids t) :=
    pop endAt typed.shape
  refine ⟨y,ids,t,1+r,d,1+m+1,after,by omega,by omega,by omega,enough,fun j q atJ slice =>
    (fixed j q atJ slice).trans (more j q atJ slice),
    ⟨typed.active,typed.shared,typed.shape,sub _ typed.model,typed.tickets⟩,?_⟩
  rw [← Nat.add_assoc]
  exact join (join begin trace) leave

def bounds (a h : Cost) : Cost :=
  ⟨max a.ticks h.ticks+1,max a.draws h.draws,max a.extra h.extra⟩

theorem conditional {cond : Schema.Operand} {yes no : Block} {start : Static.St}
    (quiet : Calls.gentle f (.If cond yes no) = true)
    (check : Static.operand p f st cond = some (.Bool,start))
    (left : Runs p f start yes u a) (right : Runs p f start no v h)
    (common : Static.meet [u,v] = some z) :
    Choices p f st (.If cond yes no) z (bounds a h) := by
  intro obs s closed live o site loc
  obtain ⟨out,q,ran,fixed,frame⟩ := test (s := s) live closed quiet check o
  have joined {x} (mem : x ∈ [u,v]) : Static.Sub p f x z := by
    obtain ⟨_,meet,sub⟩ := Static.met (p := p) (f := f) mem
    rw [common] at meet
    cases meet
    exact sub
  refine ⟨out,{condition := q},if q then yes else no,start,
      if q then u else v,if q then a else h,ran,rfl,rfl,fixed,frame,?_,?_,?_⟩
  · cases q <;> assumption
  · apply joined;cases q <;> simp
  · cases q <;> simp [bounds] <;> omega

#print axioms branch
#print axioms conditional

end Makoto.S1.HostReserve.StaticBox.Fork
