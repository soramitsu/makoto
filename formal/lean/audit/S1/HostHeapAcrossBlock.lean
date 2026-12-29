import HostHeapAcrossTrace

/-! A reusable rule for a checked block inside an arbitrary call stack.
    The metrics count executed instructions, oracle answers, and peak
    additional ordinary call depth above this frame. -/
namespace Makoto.S1.HostReserve.StaticBox.Across
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

structure Cost where
  ticks : Nat
  draws : Nat
  extra : Nat

def Cost.thenDo (a b : Cost) : Cost :=
  ⟨a.ticks+b.ticks,a.draws+b.draws,max a.extra b.extra⟩

def Cost.nested (a : Cost) : Cost := ⟨1+a.ticks+1,a.draws,a.extra+1⟩

def point (fid : Nat) (x : Window) (k : Spine Window) (saved : List (Raw.Frame Window))
    (tick : Nat) : Config Window :=
  ⟨⟨fid,.block x::k,false,false⟩,saved,tick⟩

def put {obs : Obs} (s : Memory obs) (draws : Nat) (stock : List Nat) (out : Store) : Memory obs :=
  commit s ⟨out,s.next+draws,stock⟩

def Runs (p : Schema.Program) (f : Func) (st : Static.St) (code : Block) (u : Static.St) (a : Cost) :=
  ∀ {obs : Obs} {s : Memory obs} {b : Raw.Budget} {fid : Nat} {x : Window} {k : Spine Window}
    {saved : List (Raw.Frame Window)} {tick : Nat} {rest : Block},
    Calls.declared p f = true → Calls.Stands p f s.host.calls.live →
    StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls →
    Calls.Synced b (point fid x k saved tick) s.host.calls →
    machine.rest x = code ++ rest →
    tick + a.ticks ≤ b.steps → saved.length+1+a.extra ≤ b.depth →
    a.draws ≤ s.stock.length → ∀ (o : Oracle) (root : Func),
    ∃ y stock out, machine.rest y = rest ∧ s.stock.length ≤ stock.length + a.draws ∧
      Calls.Fixed p f s.host.calls.live.store out ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put s.host.calls out) ∧
      Trace p root b o a.ticks (point fid x k saved tick) s
        (point fid y k saved (tick+a.ticks)) (put s a.draws stock out)

variable {p : Schema.Program} {f : Func} {st u z : Static.St} {xs ys : Block}
  {a b : Cost} {l i site : Nat} {loc : Span} {arg : Schema.Operand}

theorem empty : Runs p f st [] st ⟨0,0,0⟩ := by
  intro obs s b fid x k saved tick rest decl standing live sync pos time depth room o root
  exact ⟨x,s.stock,s.host.calls.live.store,pos,Nat.le_refl _,
    fun _ _ _ _ => Calls.Stays.refl,live,.done ..⟩

theorem thenDo (first : Runs p f st xs u a) (second : Runs p f u ys z b) :
    Runs p f st (xs ++ ys) z (a.thenDo b) := by
  intro obs s budget fid x k saved tick rest decl standing live sync pos time depth stock o root
  simp only [Cost.thenDo] at time depth stock ⊢
  rw [List.append_assoc] at pos
  obtain ⟨y,ids,t,place,used,fixed,typed,one⟩ :=
    first decl standing live sync pos (by omega) (by omega) (by omega) o root
  let mid := put s a.draws ids t
  have active : Calls.Stands p f mid.host.calls.live := ⟨standing.fn,standing.views,standing.back⟩
  have aligned : Calls.Synced budget (point fid y k saved (tick+a.ticks)) mid.host.calls :=
    ⟨sync.1,sync.2.1,sync.2.2.1,sync.2.2.2⟩
  obtain ⟨endPc,names,out,last,enough,more,frame,two⟩ :=
    second decl active typed aligned place (by omega) (by omega)
      (by change b.draws ≤ ids.length; omega) o root
  change ids.length ≤ names.length + b.draws at enough
  refine ⟨endPc,names,out,last,by omega,fun j d atJ slice =>
    (fixed j d atJ slice).trans (more j d atJ slice),frame,?_⟩
  have trace := one.append two
  simpa only [mid,put,commit,Machine.put,Nat.add_assoc] using trace

theorem allocate (ok : BoxOracle.check p f st l i arg = some u)
    (quiet : Calls.gentle f (call l i arg) = true) :
    Runs p f st [⟨call l i arg,site,loc⟩] u ⟨1,1,0⟩ := by
  intro obs s b fid x k saved tick rest decl standing live sync pos time depth stock o root
  obtain ⟨y,found,after⟩ := Series.head pos
  cases names : s.stock with
  | nil => simp [names] at stock
  | cons id ids =>
    obtain ⟨t,ran,frame,fixed,response⟩ :=
      progress (s := s) (Calls.declaredParts decl).2.1 live names ok quiet o
    have move : Raw.step machine p b {} (point fid x k saved tick) =
        ⟨.next,.running,point fid y k saved (tick+1)⟩ := by
      rw [Static.fetched' (c := point fid x k saved tick) (b := b) (k := k) rfl found time rfl,nextOp ok site loc]
      rfl
    have eq : put s 1 t.stock t.store = commit s t := by
      change commit s ⟨_,s.next+1,_⟩ = _
      rw [← show t.next = s.next+1 from response.1]
    refine ⟨y,t.stock,t.store,after,by rw [← names]; exact BoxOracle.enough response,fixed,frame,?_⟩
    rw [eq]
    exact single (k := k) rfl found ran frame.shape move
      (.inr ⟨x,k,l,i,arg,site,loc,y,rfl,found,rfl,response⟩)

#print axioms thenDo
#print axioms allocate

end Makoto.S1.HostReserve.StaticBox.Across
