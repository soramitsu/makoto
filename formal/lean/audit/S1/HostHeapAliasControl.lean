import HostHeapAliasRun

/-! The success branch has no fixed length. Each checked statement
    runs at the next cursor in the actual arm. After the arm is empty,
    the stored continuation is popped before executing the return. -/
namespace Makoto.S1.HostReserve.Shared.Alias
open Schema Raw Full Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def point (fid : Nat) (x : Window) (tail : Spine Window) (tick : Nat) : Config Window :=
  ⟨⟨fid,.block x::tail,false,false⟩,[],tick⟩

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {s t last : State} {x y z : Window} {k : Spine Window} {rest : Block}
    {fid tick ticks frames site : Nat} {sp : Span} {op : StmtKind}

theorem ordinary
    (pos : machine.rest x = ⟨op,site,sp⟩::rest)
    (found : machine.fetch x = some (⟨op,site,sp⟩,y))
    (valid : Good s) (effectOk : effect p f a o s op = some t)
    (slots : t.data.store.locals = (blank f).locals) (emptyPaid : s.data.store.retired = [])
    (plain : plan p {} ⟨op,site,sp⟩ = .next)
    (noBranch : ∀ arms v, op ≠ .Switch v arms) (noReturn : ∀ v, op ≠ .Return v)
    (room : tick+1 ≤ ticks)
    (after : Run p f a o (point fid y k (tick+1)) t last ticks frames) :
    Run p f a o (point fid x k tick) s last ticks (frames+1) := by
  have kept := effectKept valid effectOk
  refine precede (advice := {}) (mark := .next) ?_ ?_
    (validStep kept slots (by rw [emptyPaid]; exact List.nil_suffix)) kept.1 room ?_ ?_ after
  · change effectAt machine (engine a o) p f s (.block x::k) = _
    rw [effectAt,found]
    change perform a o p f s op = _
    cases op <;> first
      | exact (noBranch _ _ rfl).elim
      | exact (noReturn _ rfl).elim
      | simp only [perform,Shared.perform,effectOk]
  · simp only [Full.policy,point,erase,eraseFrame,List.map_cons,eraseCont,pos]
    cases op <;> first | exact (noBranch _ _ rfl).elim | simp
  · intro b _
    simp [spent,point,found,Nat.lt_succ_iff]
  · intro b time
    rw [Static.fetched' (k := k) (c := point fid x k tick) (b := b) rfl found time rfl,plain]
    rfl

theorem pop (pos : machine.rest x = []) (valid : Good s)
    (slots : s.data.store.locals = (blank f).locals) (room : tick ≤ ticks)
    (after : Run p f a o (point fid z k tick) s last ticks frames) :
    Run p f a o (point fid x (.block z::k) tick) s last ticks (frames+1) := by
  have none : machine.fetch x = none := by
    have current := machine.current x
    rw [pos,uncons] at current
    exact Option.map_eq_none_iff.mp current
  refine precede (advice := {}) (mark := .pop) ?_ ?_
    (validStep ⟨valid,.refl _⟩ slots (List.suffix_refl _)) valid room ?_ ?_ after
  · change effectAt machine (engine a o) p f s (.block x::_) = _
    rw [effectAt,none]
  · simp [Full.policy,point,erase,eraseFrame,eraseCont,pos]
  · intro b time
    simp [spent,point,none,Nat.not_lt.mpr (show tick ≤ b.steps from time)]
  · intro b _
    simp [step,dispatch,point,none,fetch,moving,Config.set]

theorem leave (found : machine.fetch x = some (⟨.Return none,site,sp⟩,y))
    (pos : machine.rest x = [⟨.Return none,site,sp⟩]) (ret : f.ret = .Unit)
    (valid : Good s) (slots : s.data.store.locals = (blank f).locals)
    (emptyCells : s.cells = []) :
    Run p f a o (point fid x [] tick) s s (tick+1) 1 := by
  have shape : (engine a o).shape p f s = true := blankTyped (s := s) slots
  have finish : (engine a o).finish p f s Full.unit = true := by
    change (s.cells.isEmpty && Full.finish p f s.data.store Full.unit) = true
    simp [emptyCells,Full.finish,Store.ids,slots,blank,ret,Full.unit,Value.live,Value.every,
      filled,Full.fits,Full.empty,Value.owners,Kind.owns]
  have reply : effectAt machine (engine a o) p f s (point fid x [] tick).live.stack =
      .ok {data := s,result := some Full.unit} := by
    change effectAt machine (engine a o) p f s [.block x] = _
    rw [effectAt,found]
    rfl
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
      simp [Full.policy,point,erase,eraseFrame,eraseCont,pos]
    have ids : (engine a o).books s = s.books := Shared.books (a := a) (o := o) s
    have noOwners : (engine a o).held Full.unit = [] := by
      simp [engine,Shared.engine,Full.unit,Value.owners,Kind.owns]
    simp only [free,Bool.false_eq_true,if_false,reply,shape,if_true,event,finish]
    refine ⟨⟨⟨choice,by simp [event,continuing]⟩,by simp [run,event,continuing],rfl,
      ⟨shape,finish,?_,?_,List.suffix_refl _⟩,[],rfl,by simp⟩,by trivial,by trivial,rfl,rfl,?_⟩
    · rw [noOwners,List.nil_append]
    · rw [noOwners,List.nil_append,ids]
      exact valid.owners
    · simpa using valid

#print axioms ordinary
#print axioms pop
#print axioms leave

end Makoto.S1.HostReserve.Shared.Alias
