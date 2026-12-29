import HostHeapForkPath

/-! Static continuations track actual block windows. An arm that returns
    skips pending pops. When it falls through each pending window may
    need one extra unit of fuel before reaching a return. -/
namespace Makoto.S1.HostReserve.StaticBox.Early
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def Tracks : List Block → Spine Window → Prop
  | [],[] => True
  | code::tail,.block x::k => machine.rest x = code ∧ Tracks tail k
  | _,_ => False

def Reaches (p : Schema.Program) (f : Func) (st : Static.St) (code : Block)
    (tail : List Block) (a : Cost) :=
  ∀ {obs : Obs} {s : Memory obs} {b : Raw.Budget} {fid : Nat} {x : Window} {k : Spine Window}
    {saved : List (Raw.Frame Window)} {tick : Nat},
    Calls.declared p f = true → Calls.Stands p f s.host.calls.live →
    StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls →
    Calls.Synced b (point fid x k saved tick) s.host.calls →
    machine.rest x = code → Tracks tail k →
    tick + a.ticks ≤ b.steps → saved.length+1+a.extra ≤ b.depth →
    a.draws ≤ s.stock.length → ∀ (o : Oracle) (root : Func),
    ∃ y q stock out ticks draws moves z arg site loc done,
      machine.rest y = [⟨.Return arg,site,loc⟩] ∧
      Calls.gentle f (.Return arg) = true ∧
      StaticFlow.action p f (fun _ => false) (.Return arg) z = some done ∧
      ticks ≤ a.ticks ∧ draws ≤ a.draws ∧ moves ≤ 2*ticks + tail.length ∧
      s.stock.length ≤ stock.length + draws ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) z (Machine.put s.host.calls out) ∧
      path p root b o moves (point fid x k saved tick) s
        (point fid y q saved (tick+ticks)) (put s draws stock out)

def Ready (p : Schema.Program) (f : Func) (a : Cost) :=
  Calls.declared p f = true ∧ a.draws ≤ a.ticks ∧
  ∃ code, f.body = some code ∧ Reaches p f (Static.begin f) code [] a

variable {p : Schema.Program} {f : Func} {st u : Static.St} {xs ys : Block}
    {tail : List Block} {a h : Cost} {arg : Option Schema.Operand} {site : Nat} {loc : Span}
    {done : Static.Out}

theorem terminal (quiet : Calls.gentle f (.Return arg) = true)
    (leave : StaticFlow.action p f (fun _ => false) (.Return arg) st = some done) :
    Reaches p f st [⟨.Return arg,site,loc⟩] tail ⟨0,0,0⟩ := by
  intro obs s b fid x k saved tick decl standing live sync pos history time depth stock o root
  exact ⟨x,k,s.stock,s.host.calls.live.store,0,0,0,st,arg,site,loc,done,pos,quiet,leave,
    Nat.le_refl _,Nat.le_refl _,Nat.zero_le _,Nat.le_refl _,fun _ _ _ _ => Calls.Stays.refl,live,.here ..⟩

theorem prepend (first : Fork.Runs p f st xs u a) (second : Reaches p f u ys tail h) :
    Reaches p f st (xs ++ ys) tail (a.thenDo h) := by
  intro obs s budget fid x k saved tick decl standing live sync pos history time depth stock o root
  simp only [Cost.thenDo] at time depth stock ⊢
  obtain ⟨y,ids,t,c,d,n,place,tc,dc,mc,used,fixed,typed,one⟩ :=
    first decl standing live sync pos (by omega) (by omega) (by omega) o root
  let state := put s d ids t
  have active : Calls.Stands p f state.host.calls.live := ⟨standing.fn,standing.views,standing.back⟩
  have aligned : Calls.Synced budget (point fid y k saved (tick+c)) state.host.calls :=
    ⟨sync.1,sync.2.1,sync.2.2.1,sync.2.2.2⟩
  obtain ⟨endPc,q,names,out,r,v,m,z,arg,site,loc,done,last,quiet,leave,tr,dr,mr,enough,more,frame,two⟩ :=
    second decl active typed aligned place history (by omega) (by omega)
      (by change h.draws ≤ ids.length; omega) o root
  change ids.length ≤ names.length + v at enough
  refine ⟨endPc,q,names,out,c+r,d+v,n+m,z,arg,site,loc,done,last,quiet,leave,
    by omega,by omega,by omega,by omega,fun j q atJ slice =>
    (fixed j q atJ slice).trans (more j q atJ slice),frame,?_⟩
  simpa only [state,put,commit,Machine.put,Nat.add_assoc] using Fork.join one two

theorem atEnd (run : Fork.Runs p f st xs u a) (quiet : Calls.gentle f (.Return arg) = true)
    (leave : StaticFlow.action p f (fun _ => false) (.Return arg) u = some done) :
    Reaches p f st (xs ++ [⟨.Return arg,site,loc⟩]) tail a := by
  have eq : a.thenDo ⟨0,0,0⟩ = a := by cases a; simp [Cost.thenDo,Nat.max_eq_left]
  rw [← eq]
  intro obs s b fid x k saved tick decl standing live sync pos history time depth stock o root
  exact prepend run (terminal quiet leave) decl standing live sync pos history time depth stock o root

#print axioms terminal
#print axioms prepend
#print axioms atEnd

end Makoto.S1.HostReserve.StaticBox.Early
