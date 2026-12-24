import DropJoins

/-! Runtime checks observe the actual state of every selected leaf.
A failed drop or replacement is a fault, including an overwrite of a
live owner even when the old and new payloads have the same bits. -/
namespace Makoto.S1.Drops

inductive Action where
  | release | install
  deriving DecidableEq

def allowed (h : Holes) (p : Path) : Action → Bool
  | .release => clear h p
  | .install => refillable h p

def after (h : Holes) (p : Path) (a : Action) : Holes :=
  let may := clearBelow p h.possible
  let must := clearBelow p h.definite
  match a with
  | .release => ⟨p :: may,p :: must⟩
  | .install => ⟨may,must⟩

def update (x : Cell) : Action → Cell
  | .release => { x with live := false, released := x.released + 1 }
  | .install => { x with live := true, installed := x.installed + 1 }

def change (s : Store) (p : Path) (a : Action) : Store :=
  fun q => if p <+: q then update (s q) a else s q

def enabled (s : Store) (p : Path) (a : Action) (q : Path) : Bool :=
  if p <+: q then (s q).live == decide (a = .release) else true

def step (layout : Layout) (p : Path) (a : Action) (s : Store) : Except Fault Store :=
  if layout.all (enabled s p a) then .ok (change s p a)
  else .error ⟨0,0,"invalid-owner",1⟩

variable {layout : Layout} {s t : Store} {h : Holes} {p q : Path} {a : Action}

theorem performed (input : Models layout h s) (ok : allowed h p a = true) :
    step layout p a s = .ok (change s p a) := by
  apply if_pos
  rw [List.all_eq_true]
  intro q m
  by_cases d : p <+: q
  · cases a with
    | release => simp [enabled,d,live input ok m d]
    | install => simp [enabled,d,vacant input ok m d]
  · simp [enabled,d]

theorem changed (input : Models layout h s) (ok : allowed h p a = true) :
    Models layout (after h p a) (change s p a) := by
  constructor
  · intro q m off
    by_cases d : p <+: q
    · cases a with
      | release => exact ⟨p,List.mem_cons_self,d⟩
      | install => simp [change,d,update] at off
    · rw [change,if_neg d] at off
      obtain ⟨r,prev,hit⟩ := input.possible q m off
      have kept := (clear_iff (p := p)).mpr ⟨prev,fun sub => d (sub.trans hit)⟩
      cases a with
      | release => exact ⟨r,List.mem_cons_of_mem _ kept,hit⟩
      | install => exact ⟨r,kept,hit⟩
  · rintro q m ⟨r,mem,hit⟩
    by_cases d : p <+: q
    · cases a with
      | release => simp [change,d,update]
      | install =>
        have rel := List.prefix_or_prefix_of_prefix hit d
        obtain ⟨prev,off⟩ := clear_iff.mp mem
        have pre : r <+: p := rel.resolve_right off
        have same := no_ancestor ok (input.included prev) pre
        exact (off (by rw [same]; exact List.prefix_rfl)).elim
    · rw [change,if_neg d]
      have kept : r ∈ clearBelow p h.definite := by
        cases a with
        | install => exact mem
        | release =>
          exact (List.mem_cons.mp mem).resolve_left (fun eq => d (eq ▸ hit))
      exact input.definite q m ⟨r,(clear_iff.mp kept).1,hit⟩
  · intro q m
    have eq := input.balance q m
    by_cases d : p <+: q
    · cases a with
      | release =>
        simp [Balanced,live input ok m d] at eq
        simpa [Balanced,change,update,d] using eq
      | install =>
        simp [Balanced,vacant input ok m d] at eq
        simp [Balanced,change,update,d,eq]
    · simpa [change,d] using eq
  · intro q hit
    have kept (mem : q ∈ clearBelow p h.definite) :
        q ∈ clearBelow p h.possible := by
      obtain ⟨r,d⟩ := clear_iff.mp mem
      exact clear_iff.mpr ⟨input.included r,d⟩
    cases a with
    | release => exact List.mem_cons.mpr ((List.mem_cons.mp hit).imp_right kept)
    | install => exact kept hit

def returned (layout : Layout) (own : Path → Bool) (h : Holes) :=
  layout.all fun q => if own q then h.definite.any (·.isPrefixOf q) else clear h q

def Settled (layout : Layout) (own : Path → Bool) (s : Store) :=
  ∀ q ∈ layout, (s q).live = !own q ∧
    (s q).installed = (s q).released + (!own q).toNat

theorem accounted {own : Path → Bool} (input : Models layout h s)
    (ok : returned layout own h = true) : Settled layout own s := by
  intro q m
  have found := List.all_eq_true.mp ok q m
  have eq : (s q).live = !own q := by
    cases e : own q with
    | false =>
      rw [if_neg (by simp [e])] at found
      exact live input found m List.prefix_rfl
    | true =>
      rw [if_pos e] at found
      obtain ⟨p,hit,d⟩ := List.any_eq_true.mp found
      exact input.definite q m ⟨p,hit,List.isPrefixOf_iff_prefix.mp d⟩
  exact ⟨eq,by simpa [Balanced,eq] using input.balance q m⟩

end Makoto.S1.Drops
