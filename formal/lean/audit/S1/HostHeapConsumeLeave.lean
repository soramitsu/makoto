import HostHeapConsumeControl

/-! The final arm pop leaves the Core tick count unchanged. The
    top-level return runs only after the last cell was retired. -/
namespace Makoto.S1.HostReserve.Shared.Consume
open Schema Raw Full Raw.Full.SharedHeap
open Alias (blank)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def ends (s : State) : Post := fun _ t => t = home s

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {s : State} {x y z : Window} {k : Spine Window}
    {fid tick ticks frames site : Nat} {sp : Span}

theorem pop (pos : machine.rest x = []) (valid : Good s)
    (slots : s.data.store.locals = (blank f).locals) (room : tick ≤ ticks)
    (after : Run p f a o (pc fid z k [] tick) (home s) ticks frames (ends s)) :
    Run p f a o (pc fid x (.block z::k) [] tick) (home s) ticks (frames+1) (ends s) := by
  have none : machine.fetch x = none := by
    have current := machine.current x
    rw [pos,uncons] at current
    exact Option.map_eq_none_iff.mp current
  refine precede (advice := {}) (mark := .pop) ?_ ?_
    (validStep ⟨valid,.refl _⟩ slots (List.suffix_refl _)) valid room (Nat.le_succ _) ?_ ?_ (fun _ _ h => h) after
  · change effectAt machine (engine a o) p f (home s) (.block x::_) = _
    rw [effectAt,none]
  · simp [Full.policy,pc,StaticBox.Across.point,erase,eraseFrame,eraseCont,pos]
  · intro b time
    simp [spent,pc,StaticBox.Across.point,none,Nat.not_lt.mpr (show tick ≤ b.steps from time)]
  · intro b _ _
    simp [step,dispatch,pc,StaticBox.Across.point,none,fetch,moving,Config.set]

theorem leave (found : machine.fetch x = some (⟨.Return none,site,sp⟩,y))
    (pos : machine.rest x = [⟨.Return none,site,sp⟩]) (ret : f.ret = .Unit)
    (valid : Good s) (slots : s.data.store.locals = (blank f).locals)
    (emptyCells : s.cells = []) :
    Run p f a o (pc fid x [] [] tick) (home s) (tick+1) 1 (ends s) := by
  have shape : (engine a o).shape p f (home s) = true := Alias.blankTyped (s := s) slots
  have finish : (engine a o).finish p f (home s) Full.unit = true := by
    change (s.cells.isEmpty && Full.finish p f s.data.store Full.unit) = true
    simp [emptyCells,Full.finish,Store.ids,slots,blank,ret,Full.unit,Value.live,Value.every,
      filled,Full.fits,Full.empty,Value.owners,Kind.owns]
  have reply : effectAt machine (engine a o) p f (home s) (pc fid x [] [] tick).live.stack =
      .ok {data := home s,result := some Full.unit} := by
    change effectAt machine (engine a o) p f (home s) [.block x] = _
    rw [effectAt,found]
    rfl
  intro b fuel _ _ _
  cases fuel with
  | zero => exact ⟨rfl,.inr (by decide)⟩
  | succ n =>
    rw [drive]
    by_cases short : b.steps ≤ tick
    · have spent' : spent machine b (pc fid x [] [] tick) = true := by simp [spent,pc,StaticBox.Across.point,found,short]
      rw [if_pos spent']
      exact ⟨rfl,.inl (Nat.lt_succ_of_le short)⟩
    have free : spent machine b (pc fid x [] [] tick) = false := by simp [spent,pc,StaticBox.Across.point,found,short]
    have event : step machine p b {} (pc fid x [] [] tick) =
        ⟨.ret,.returned,pc fid y [] [] (tick+1)⟩ := by
      rw [Static.fetched' (k := []) rfl found (Nat.lt_of_not_ge short) rfl]
      rfl
    have choice : ({} : Advice) ∈ Full.policy.choices (erase machine (pc fid x [] [] tick)) := by
      simp [Full.policy,pc,StaticBox.Across.point,erase,eraseFrame,eraseCont,pos]
    have ids : (engine a o).books (home s) = s.books := books (a := a) (o := o) (home s)
    have noOwners : (engine a o).held Full.unit = [] := by
      simp [engine,Full.unit,Value.owners,Kind.owns]
    simp only [free,Bool.false_eq_true,if_false,reply,shape,if_true,event,finish]
    refine ⟨⟨⟨choice,by simp [event,continuing]⟩,by simp [run,event,continuing],rfl,
      ⟨shape,finish,?_,?_,List.suffix_refl _⟩,[],rfl,by simp⟩,by trivial,rfl,rfl,?_,rfl⟩
    · rw [noOwners,List.nil_append]
    · rw [noOwners,List.nil_append,ids]
      exact valid.owners
    · simpa using valid

#print axioms pop
#print axioms leave
end Makoto.S1.HostReserve.Shared.Consume
