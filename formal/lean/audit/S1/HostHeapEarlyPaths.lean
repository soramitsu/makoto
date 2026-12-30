import HostHeapEarlyRoute
import HostHeapForkBranch

/-! Only an exhausted block may resume its enclosing suffix. Branch
    selection schedules that suffix, so a direct return can discard it
    and a fallthrough can spend one fuel unit to pop the empty block. -/
namespace Makoto.S1.HostReserve.StaticBox.Early
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u : Static.St} {xs ys : Block}
    {tail : List Block} {a h : Cost} {op : StmtKind} {site : Nat} {loc : Span}

theorem resume (run : Reaches p f st xs tail a) : Reaches p f st [] (xs::tail) a := by
  intro obs s b fid x k saved tick decl standing live sync pos history time depth stock o root
  cases k with
  | nil => contradiction
  | cons top k =>
    cases top with
    | loop => contradiction
    | block y =>
      obtain ⟨here,tracks⟩ := history
      have leave : path p root b o 1 (point fid x (.block y::k) saved tick) s
          (point fid y k saved tick) s := Fork.pop pos live.shape
      have aligned : Calls.Synced b (point fid y k saved tick) s.host.calls :=
        ⟨sync.1,sync.2.1,sync.2.2.1,sync.2.2.2⟩
      obtain ⟨w,q,ids,t,c,d,n,z,arg,i,sp,done,last,quiet,ret,tc,dc,mc,used,fixed,typed,trace⟩ :=
        run decl standing live aligned here tracks time depth stock o root
      exact ⟨w,q,ids,t,c,d,1+n,z,arg,i,sp,done,last,quiet,ret,tc,dc,
        by simp only [List.length_cons];omega,used,fixed,typed,Fork.join leave trace⟩

def Choice (p : Schema.Program) (f : Func) (st : Static.St) (op : StmtKind)
    (xs : Block) (tail : List Block) (a : Cost) :=
  ∀ {obs : Obs} {s : Memory obs},
    Static.Closed p f → StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls →
    ∀ (o : Oracle) (site : Nat) (loc : Span),
    ∃ out adv arm mid cost,
      HostReserve.perform o p s op =
        .ok {data := put s 0 s.stock out,advice := adv} ∧
      Raw.plan p adv ⟨op,site,loc⟩ = .enter arm ∧ adv.moreTasks = false ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) mid (Machine.put s.host.calls out) ∧
      Reaches p f mid arm (xs::tail) cost ∧
      cost.ticks+1 ≤ a.ticks ∧ cost.extra ≤ a.extra ∧ cost.draws ≤ a.draws

theorem branch (ok : Choice p f st op xs tail a) :
    Reaches p f st (⟨op,site,loc⟩::xs) tail a := by
  intro obs s b fid x k saved tick decl standing live sync pos history time depth stock o root
  obtain ⟨y,found,after⟩ := Series.head pos
  obtain ⟨out,adv,arm,mid,cost,ran,plan,solo,fixed,frame,run,room,cap,limit⟩ :=
    ok (s := s) (Calls.declaredParts decl).2.1 live o site loc
  let state := put s 0 s.stock out
  let c := point fid (machine.start arm) (.block y::k) saved (tick+1)
  have begin : path p root b o 1 (point fid x k saved tick) s c state :=
    Fork.push found ran frame.shape plan solo (by omega)
  have active : Calls.Stands p f state.host.calls.live := ⟨standing.fn,standing.views,standing.back⟩
  have aligned : Calls.Synced b c state.host.calls := ⟨sync.1,sync.2.1,sync.2.2.1,sync.2.2.2⟩
  obtain ⟨w,q,ids,t,r,d,m,z,arg,i,sp,done,last,quiet,ret,rt,rd,rm,enough,more,typed,trace⟩ :=
    run (s := state) (fid := fid) (x := machine.start arm) (k := .block y::k) (saved := saved)
      (tick := tick+1) decl active frame aligned (machine.init _) ⟨after,history⟩
      (by omega) (by omega) (by change cost.draws ≤ s.stock.length; omega) o root
  simp only [List.length_cons] at rm
  refine ⟨w,q,ids,t,1+r,d,1+m,z,arg,i,sp,done,last,quiet,ret,by omega,by omega,by omega,
    enough,fun j q atJ slice => (fixed j q atJ slice).trans (more j q atJ slice),typed,?_⟩
  rw [← Nat.add_assoc]
  exact Fork.join begin trace

theorem conditional {cond : Schema.Operand} {yes no : Block}
    (quiet : Calls.gentle f (.If cond yes no) = true)
    (check : Static.operand p f st cond = some (.Bool,u))
    (left : Reaches p f u yes (xs::tail) a) (right : Reaches p f u no (xs::tail) h) :
    Choice p f st (.If cond yes no) xs tail (Fork.bounds a h) := by
  intro obs s closed live o site loc
  obtain ⟨out,q,ran,fixed,frame⟩ := Fork.test (s := s) live closed quiet check o
  refine ⟨out,{condition := q},if q then yes else no,u,
    if q then a else h,ran,rfl,rfl,fixed,frame,?_,?_⟩
  · cases q <;> assumption
  · cases q <;> simp [Fork.bounds] <;> omega

#print axioms resume
#print axioms branch
#print axioms conditional

end Makoto.S1.HostReserve.StaticBox.Early
