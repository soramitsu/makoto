import HostTypedFloor

/-! A control return cannot remove the holder and replace it with a later
    invocation of the same function. The suspended caller continuations are
    identical on return from the segment. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192


variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {f : Func} {b : Raw.Budget}
  {cfg last cut : Raw.Config C} {s t root u : Calls.State} {n k slot : Nat}

namespace Floor

variable {base : List (Raw.Frame C)}

private theorem actKeeps {op : Raw.Op} (old : base <:+ cfg.saved)
    (height : base.length ≤ (Raw.act cur b cfg op).state.saved.length) :
    base <:+ (Raw.act cur b cfg op).state.saved := by
  cases op <;> simp only [Raw.act] at height ⊢ <;> try exact old
  case jump => split <;> exact old
  case call =>
    split
    · exact old
    · exact old.trans (List.suffix_cons _ _)
  case ret =>
    split
    · exact old
    · rename_i a tail hit
      rw [hit] at old height
      rcases List.suffix_cons_iff.mp old with eq | low
      · simp [eq] at height
        omega
      · exact low

theorem stepKeeps {a : Raw.Advice} (old : base <:+ cfg.saved)
    (height : base.length ≤ (Raw.step cur p b a cfg).state.saved.length) :
    base <:+ (Raw.step cur p b a cfg).state.saved := by
  match top : cfg.live.stack with
  | [] => simp only [Raw.step,top,Raw.dispatch]; exact old
  | .loop _ phase _ :: _ =>
    simp only [Raw.step,top,Raw.dispatch]
    cases phase <;> simp only [Raw.phaseStep] <;> (repeat' split) <;> exact old
  | .block w :: _ =>
    simp only [Raw.step,top,Raw.dispatch] at height ⊢
    cases hit : cur.fetch w with
    | none => exact old
    | some pair =>
      obtain ⟨stmt,next⟩ := pair
      rw [hit] at height
      simp only [Raw.fetch] at height ⊢
      split
      · exact old
      · split
        · exact old
        · rename_i ready room
          rw [if_neg ready,if_neg room] at height
          exact actKeeps old height

theorem Pinned.height (h : Pinned root slot cfg s) : cfg.saved.length = s.saved.length := by
  simpa only [List.length_map] using congrArg List.length h.saved

theorem savedAt (ok : scan cur p f b root slot n cfg s = some (last,t))
    (path : Live cur Calls.engine p f b k cfg s cut u) (within : k ≤ n)
    (old : base <:+ cfg.saved) (size : base.length = root.saved.length) :
    base <:+ cut.saved := by
  induction path generalizing n with
  | here => exact old
  | @more k c z m v d go later ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨_,_,w,go',tail⟩ := succ ok
      cases go.1.symm.trans go'.1
      have held := (along tail (.here ..) (Nat.zero_le _)).1
      have height := held.floor
      rw [← held.height,← size] at height
      exact ih tail (by omega) (stepKeeps old height)

#print axioms stepKeeps
#print axioms savedAt
end Floor

theorem Protected.suspended (ok : Protected cur p f b n cfg s last t slot)
    (path : Live cur Calls.engine p f b k cfg s cut u) (within : k ≤ n) :
    cfg.saved <:+ cut.saved :=
  Floor.savedAt ok path within (List.suffix_refl _) (ok.along (.here ..) (Nat.zero_le _)).1.height

theorem Protected.untouched (ok : Protected cur p f b n cfg s last t slot)
    (path : Live cur Calls.engine p f b k cfg s cut u) (strict : k < n)
    (atHolder : u.saved.length = s.saved.length)
    {block next : C} {tail : Raw.Spine C} {stmt : Schema.Stmt}
    (atBlock : cut.live.stack = .block block :: tail)
    (hit : cur.fetch block = some (stmt,next)) :
    slot ∉ Calls.touched stmt.kind ∧ slot ∉ Floor.reads stmt.kind := by
  have clear := (ok.along path (Nat.le_of_lt strict)).2 strict atHolder
  rw [atBlock,Floor.clear,hit] at clear
  exact of_decide_eq_true clear

theorem Protected.balanced (ok : Protected cur p f b n cfg s last t slot) :
    last.saved = cfg.saved ∧ last.live.fid = cfg.live.fid ∧
    t.saved = s.saved ∧ t.live.fid = s.live.fid ∧ t.room = s.room ∧
    t.live.views = s.live.views ∧ t.live.back = s.live.back ∧ t.live.dst = s.live.dst ∧
    s.live.store.locals[slot]? = some Raw.Full.empty ∧
    t.live.store.locals[slot]? = s.live.store.locals[slot]? := by
  have h := (ok.along (.here ..) (Nat.zero_le _)).1
  have endAt := (ok.along ok.live (Nat.le_refl _)).1
  have len := (Floor.reached ok).2
  have saved := (ok.suspended ok.live (Nat.le_refl _)).eq_of_length
    (h.height.trans (len.symm.trans endAt.height.symm))
  obtain ⟨a,seen,_,_,_,_,empty⟩ := h.holder
  simp only [Nat.sub_self,List.drop_zero,Calls.State.acts,List.cons.injEq] at seen
  rw [← seen.1] at empty
  obtain ⟨w,held,fid,views,back,dst,slotAt⟩ := endAt.holder
  simp only [len,Nat.sub_self,List.drop_zero,Calls.State.acts,List.cons.injEq] at held
  rw [← held.1] at fid views back dst slotAt
  have room := endAt.room
  rw [len] at room
  exact ⟨saved.symm,endAt.live.trans (fid.trans h.live.symm),held.2,fid,
    Nat.add_right_cancel room,views,back,dst,empty,slotAt.trans empty.symm⟩

#print axioms Protected.suspended
#print axioms Protected.untouched
#print axioms Protected.balanced
end Makoto.S1.Cooperative.Network.Typed.Fork
