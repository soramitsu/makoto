import HostHeapExportReturn

/-! The successful path exposes every intermediate owner table.
    Its final step transfers the remaining cell to the returned value,
    including the no-cell case when the selected allocation was denied. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
open Alias (point)

abbrev Result := Answer Window State (Option Cell)

def Final (p : Schema.Program) (f : Func) (a : Interface) (o : Heap.Oracle)
    (args : List Full.Value) (base : Nat) (u : Pending) (count : Nat) (out : Result) :=
  u.draw < count ∧ out.memory.data.next = base+count ∧
  out.memory.data.store.ids = [] ∧ out.memory.cells = [] ∧ Issued p a o args base u out.value ∧
  ∃ cuts, out.history = cuts ++ [out.memory] ∧
    ∀ t ∈ cuts, ∃ z, Aligned p f a o args base z t

def Run (p : Schema.Program) (f : Func) (a : Interface) (o : Heap.Oracle)
    (args : List Full.Value) (base : Nat) (u : Pending) (count : Nat)
    (c : Config Window) (s : State) (cost : Nat) :=
  ∀ (b : Budget) (fuel : Nat), fuel ≤ s.data.stock.length →
    match drive machine (engine a o) p f b fuel c s with
    | .rejected why .. => why = .limit ∧ (b.steps < c.ticks+cost ∨ fuel < cost)
    | .success out =>
      Full.Correct machine (engine a o) p f b c s out ∧
      out.state.ticks = c.ticks+cost ∧ out.history.length = cost ∧
      Final p f a o args base u count out

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {args : List Full.Value} {base count fid tick site : Nat} {r : Inventory} {s : State}
    {op : StmtKind} {u : Pending} {x y : Window} {sp : Span}

theorem finish (h : Header p f a) (good : Static.Admissible p f args)
    (inv : Aligned p f a o args base r s)
    (pos : machine.rest x = [⟨op,site,sp⟩])
    (found : machine.fetch x = some (⟨op,site,sp⟩,y))
    (ok : complete f a r op = some (u,count)) :
    Run p f a o args base u count (point fid x [] tick) s 1 := by
  obtain ⟨c,rfl,prior,time,empty,issued,ran,valid⟩ := returned h good inv ok
  have reply : effectAt machine (engine a o) p f s (point fid x [] tick).live.stack =
      .ok {data := released s,result := some c} := by
    change effectAt machine (engine a o) p f s [.block x] = _
    rw [effectAt,found]
    exact ran
  intro b fuel _
  cases fuel with
  | zero => exact ⟨rfl,.inr (by decide)⟩
  | succ n =>
    rw [drive]
    by_cases short : b.steps ≤ tick
    · have spent' : spent machine b (point fid x [] tick) = true := by simp [spent,point,found,short]
      rw [if_pos spent']
      exact ⟨rfl,.inl (Nat.lt_succ_of_le short)⟩
    have free : spent machine b (point fid x [] tick) = false := by simp [spent,point,found,short]
    have event : step machine p b {} (point fid x [] tick) =
        ⟨.ret,.returned,point fid y [] (tick+1)⟩ := by
      rw [Static.fetched' (k := []) rfl found (Nat.lt_of_not_ge short) rfl]
      rfl
    have choice : ({} : Advice) ∈ Full.policy.choices (erase machine (point fid x [] tick)) := by
      simp [Full.policy,point,erase,eraseFrame,eraseCont,pos,leave]
    simp only [free,Bool.false_eq_true,if_false,reply,valid.1,if_true,event,valid.2.1]
    exact ⟨⟨⟨choice,by simp [event,continuing]⟩,by simp [run,event,continuing],rfl,
      valid,[],rfl,by simp⟩,rfl,rfl,prior,time,empty,rfl,issued,[],rfl,by simp⟩

#print axioms finish
end Makoto.S1.HostReserve.Shared.Export
