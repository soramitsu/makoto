import HostHeapRecurEffect
import HostHeapRecurAllocate
import HostHeapRecurCall
import HostHeapRecurAnswer

/-! Connect a fetched Core instruction and the allocation-aware
    data effect to one mixed interpreter transition. The continuation
    can start on a different control stack after a call or return. -/
namespace Makoto.S1.HostReserve.VC.Recur
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Count (num ty resultTy Pool site readNum readBit writeSlot fitsNum numberLive free grantValue)


variable {j : Job} {h : Header} {s : Scope} {r u : Pool} {i id t cost : Nat}
    {finish : Point → Prop} {ids : List Nat}

variable {v z : State} {out : Bool → State} {k : Spine Window}
    {a : Advice} {m : Raw.Mark} {w y : Window} {op : StmtKind}
    {siteId : Nat} {span : Span} {d : Config Window}

theorem instruction
    (pos : machine.fetch w = some (⟨op,siteId,span⟩,y))
    (room : t < j.b.steps) (simple : a.moreTasks = false)
    (effect : ∀ grant, ∀ x : Machine.Choice j.obs,
      site j.p v op grant x = .ok {data := out grant,advice := a})
    (control : Raw.act machine j.b (s.cfg h (t+1) (.block y::k))
      (Raw.plan j.p a ⟨op,siteId,span⟩) = ⟨m,.running,d⟩)
    (shaped : ∀ grant, Calls.shape j.p (out grant).calls = true)
    (later : ∀ grant, j.Prefix ⟨d,out grant⟩ cost finish) :
    j.Prefix ⟨s.cfg h t (.block w::k),v⟩ (cost+1) finish := by
  apply step (m := m) (a := a) _ _ _ shaped later
  · simp [spent,Scope.cfg,pos,room]
  · intro grant x
    simp only [Scope.cfg,select,operation,effectAt,pos]
    exact effect grant x
  · have enough : ¬t+1 > j.b.steps := Nat.not_lt.mpr room
    simp only [Raw.step,Raw.dispatch,Scope.cfg,pos,Raw.fetch,simple,Bool.and_false,
      Bool.false_eq_true,ite_false,enough]
    exact control

theorem linear
    (pos : machine.fetch w = some (⟨op,siteId,span⟩,y)) (room : t < j.b.steps)
    (plan : Raw.plan j.p {} ⟨op,siteId,span⟩ = .next)
    (effect : ∀ grant, ∀ x : Machine.Choice j.obs, site j.p v op grant x = .ok {data := z})
    (shaped : Calls.shape j.p z.calls = true)
    (later : j.Prefix ⟨s.cfg h (t+1) (.block y::k),z⟩ cost finish) :
    j.Prefix ⟨s.cfg h t (.block w::k),v⟩ (cost+1) finish :=
  instruction (a := {}) (m := .next) (out := fun _ => z) pos room rfl effect
    (by rw [plan];rfl) (fun _ => shaped) (fun _ => later)

theorem pop (done : machine.fetch w = none)
    (shaped : Calls.shape j.p v.calls = true)
    (later : j.Prefix ⟨s.cfg h t k,v⟩ cost finish) :
    j.Prefix ⟨s.cfg h t (.block w::k),v⟩ (cost+1) finish := by
  apply step (m := .pop) (a := {}) (out := fun _ => v) _ _ _
    (fun _ => shaped) (fun _ => later)
  · simp [spent,Scope.cfg,done]
  · intro grant x
    simp only [Scope.cfg,select,operation,effectAt,done]
    rfl
  · simp only [Raw.step,Raw.dispatch,Scope.cfg,done,Raw.fetch]
    rfl

def Header.choose (h : Header) (i : Nat) :=
  Cont.block (machine.start (if 0 < i then h.body else [])) :: h.outer 2

theorem enter (ok : Layout j.p j.f h) (saved : s.Valid j.p) (bound : i < 2^64)
    (room : t+2 ≤ j.b.steps)
    (later : j.Prefix ⟨s.cfg h (t+2) (h.choose i),tested s h r i⟩ cost finish) :
    j.Prefix ⟨s.cfg h t (h.outer 0),initial s h r i⟩ (cost+2) finish := by
  apply linear (op := guardOp) (siteId := 0) (span := h.test) (y := ⟨h.code,1⟩)
    (z := tested s h r i) rfl (by omega) rfl (fun _ _ => compared ok)
    (testShape ok saved bound)
  apply instruction (op := h.kind) (siteId := 1) (span := h.split) (y := ⟨h.code,2⟩)
    (m := .enter) (a := {condition := decide (0 < i)}) (out := fun _ => tested s h r i)
    rfl (by omega) rfl (fun _ _ => branched ok) _ (fun _ => testShape ok saved bound)
    (fun _ => later)
  simp only [Raw.plan,Header.kind,Bool.false_eq_true,if_false,decide_eq_true_eq]
  rfl

#print axioms instruction
#print axioms linear
#print axioms pop
#print axioms enter

end Makoto.S1.HostReserve.VC.Recur
