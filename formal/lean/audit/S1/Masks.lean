import Cuts

/-! Definite initialization at a pre-head (04 §§2.6, 9.7). Each path's
transfer at one root is identity, constant false or constant true. Keep
different outgoing depths separate until the loop that consumes them.
The analysis enumerates paths to express the intersections extensionally.
It does not enumerate loop iterations or evaluate branch predicates. -/
namespace Makoto.S1.Masks

open Join Cuts
variable {A V : Type} {n i : Nat}

inductive Bit where
  | keep | kill | gen

def Bit.eval (b : Bool) : Bit → Bool
  | .keep => b
  | .kill => false
  | .gen => true

def Bit.follow (a : Bit) : Bit → Bit
  | .keep => a
  | b => b

theorem Bit.chain (a b : Bit) (x : Bool) :
    (a.follow b).eval x = b.eval (a.eval x) := by cases b <;> rfl

theorem Bit.monotone (a : Bit) {x : Bool} (h : a.eval x = true) :
    a.eval true = true := by cases a <;> first | rfl | contradiction

-- The sparse Mask in symex/initialization.rs encodes keep by an absent
-- key, kill by false and gen by true. Paths with identical destinations
-- may be merged before or after sequencing.
def Bit.meet : Bit → Bit → Bit
  | .kill, _ | _, .kill => .kill
  | .gen, .gen => .gen
  | _, _ => .keep

theorem Bit.intersection (a b : Bit) (x : Bool) :
    (a.meet b).eval x = (a.eval x && b.eval x) := by
  cases a <;> cases b <;> cases x <;> rfl

theorem Bit.distribute (a b d : Bit) :
    (a.meet b).follow d = (a.follow d).meet (b.follow d) ∧
      d.follow (a.meet b) = (d.follow a).meet (d.follow b) := by
  cases a <;> cases b <;> cases d <;> exact ⟨rfl,rfl⟩

abbrev Delta := Nat → Bit
abbrev Mask := Nat → Bool

def chain (a b : Delta) : Delta := fun i => (a i).follow (b i)
def keep : Delta := fun _ => .keep
def untouch : Mask := fun _ => false
def union (a b : Mask) : Mask := fun i => a i || b i

inductive Jump where
  | normal
  | brk (depth : Nat)
  | cont (depth : Nat)

def Jump.again : Jump → Bool
  | .normal | .cont 0 => true
  | _ => false

def Jump.outer : Jump → Jump
  | .brk 0 => .normal
  | .brk (d+1) => .brk d
  | .cont (d+1) => .cont d
  | _ => .normal

def observe : Flow V → Option Jump
  | .next => some .normal
  | .brk d => some (.brk d)
  | .cont d => some (.cont d)
  | _ => none

structure Route where
  jump : Jump
  change : Delta

structure Plan where
  touched : Mask
  edges : List Route

def backs (es : List Route) := es.filter fun e => e.jump.again

-- Entry is always an incoming edge. Thus an initially absent version
-- cannot be manufactured by a write found only inside the loop.
def pre (es : List Route) : Delta := fun i =>
  if (backs es).all (fun e => (e.change i).eval true) then .keep else .kill

theorem compact (es : List Route) (i : Nat) :
    (backs es).foldr (fun e prior => (e.change i).meet prior) Bit.keep = pre es i := by
  unfold pre
  induction backs es with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldr_cons,ih,List.all_cons]
    cases e.change i <;> cases rest.all (fun r => (r.change i).eval true) <;> rfl

theorem pre_iff (es : List Route) (i : Nat) (b : Bool) :
    (pre es i).eval b = true ↔
      b = true ∧ ∀ e ∈ backs es, (e.change i).eval b = true := by
  cases b <;> unfold pre <;> split <;> simp_all [List.all_eq_true, Bit.eval]

theorem idempotent (es : List Route) (d : Delta) :
    chain (pre es) (chain (pre es) d) = chain (pre es) d := by
  funext j
  simp only [chain, pre]
  split <;> cases d j <;> rfl

-- Recomputing incoming masks from the reduced head preserves exactly
-- the same bits. Both implications matter for definite initialization.
theorem fixed (es : List Route) (i : Nat) (b : Bool) :
    (pre es i).eval b = true ↔
      b = true ∧ ∀ e ∈ backs es, (e.change i).eval ((pre es i).eval b) = true := by
  constructor
  · intro h
    obtain ⟨eq,all⟩ := (pre_iff ..).mp h
    subst b
    rw [h]
    exact ⟨rfl,all⟩
  · rintro ⟨rfl,all⟩
    exact (pre_iff ..).mpr ⟨rfl,fun e h => Bit.monotone _ (all e h)⟩

def follow (right : List Route) (e : Route) : List Route :=
  match e.jump with
  | .normal => right.map fun r => ⟨r.jump, chain e.change r.change⟩
  | _ => [e]

def leave (es : List Route) (e : Route) : Option Route :=
  if e.jump.again then none else some ⟨e.jump.outer,chain (pre es) e.change⟩

def sequence (a b : Plan) : Plan :=
  ⟨union a.touched b.touched, a.edges.flatMap (follow b.edges)⟩

def choice (a b : Plan) : Plan :=
  ⟨union a.touched b.touched, a.edges ++ b.edges⟩

def looping (a : Plan) : Plan :=
  ⟨a.touched, a.edges.filterMap (leave a.edges)⟩

-- Leaf annotations account for generation, moves and whole-root drops.
-- Projected writes and mutable loans may touch a root without killing or
-- generating it. Their transfer is keep and the root belongs to touched.
structure Effect where
  touched : Mask
  change : Delta

def single (j : Jump) : Plan := ⟨untouch,[⟨j,keep⟩]⟩

abbrev Hints (A V : Type) := Code (Store A) V → Effect

def scan (h : Hints A V) : Code (Store A) V → Plan
  | .skip | .check _ => single .normal
  | .brk d => single (.brk d)
  | .cont d => single (.cont d)
  | .ret _ | .abort _ => ⟨untouch,[]⟩
  | .seq a b => sequence (scan h a) (scan h b)
  | .branch _ a b => choice (scan h a) (scan h b)
  | .loop _ _ a => looping (scan h a)
  | c@(.act _) | c@(.call ..) => ⟨(h c).touched,[⟨.normal,(h c).change⟩]⟩

def Good (c : Layout A n) (s : Store A) (i : Nat) :=
  ∃ x, s i = some x ∧ c.wf i x

structure Holds (c : Layout A n) (m : Mask) (d : Delta) (s t : Store A) : Prop where
  frame : ∀ i, i < c.width → m i = false → t i = s i
  init : ∀ i, i < c.width → ∀ b, (b = true → Good c s i) →
    (d i).eval b = true → Good c t i

variable {c : Layout A n} {s t u : Store A} {ma mb : Mask} {da db : Delta}

theorem Holds.same : Holds c untouch keep s s :=
  ⟨fun _ _ _ => rfl,fun _ _ _ input => input⟩

theorem Holds.weaken (a : Holds c ma da s t)
    (sub : ∀ i, mb i = false → ma i = false) : Holds c mb da s t :=
  ⟨fun j hj h => a.frame j hj (sub j h),a.init⟩

theorem Holds.trans (a : Holds c ma da s t) (b : Holds c mb db t u) :
    Holds c (union ma mb) (chain da db) s u := by
  constructor
  · intro j hj h
    obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp h
    exact (b.frame j hj r).trans (a.frame j hj l)
  · intro j hj x input out
    rw [chain,Bit.chain] at out
    exact b.init j hj _ (a.init j hj x input) out

theorem Holds.back {es : List Route} {j : Jump}
    (a : Holds c ma da s t) (mem : (⟨j,da⟩ : Route) ∈ backs es) :
    Holds c ma (pre es) s t :=
  ⟨a.frame, fun k hk x input out =>
    a.init k hk x input (((pre_iff ..).mp out).2 _ mem)⟩

theorem Holds.enter (a : Holds c ma da s t) (es : List Route) :
    Holds c ma (chain (pre es) da) s t := by
  refine ⟨a.frame,?_⟩
  intro j hj x input out
  rw [chain,Bit.chain] at out
  exact a.init j hj _ (fun h => input (((pre_iff ..).mp h).1)) out

def Covered (c : Layout A n) (a : Plan) (s t : Store A) (x : Flow V) :=
  ∀ j, observe x = some j → ∃ d, (⟨j,d⟩ : Route) ∈ a.edges ∧ Holds c a.touched d s t

variable {a b : Plan} {x : Flow V}

private theorem stop (first : Covered c a s t x) (ends : x ≠ .next) :
    Covered c (sequence a b) s t x := by
  intro j h
  obtain ⟨d,m,r⟩ := first j h
  refine ⟨d,List.mem_flatMap.mpr ⟨_,m,?_⟩,r.weaken fun _ z => (Bool.or_eq_false_iff.mp z).1⟩
  cases x <;> simp [observe] at h ends
  all_goals subst j; exact List.mem_cons_self

private theorem through (first : Covered c a s t (Flow.next (V := V)))
    (rest : Covered c b t u x) : Covered c (sequence a b) s u x := by
  intro j h
  obtain ⟨d,m,r⟩ := first .normal rfl
  obtain ⟨e,n,h'⟩ := rest j h
  exact ⟨_,List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,n,rfl⟩⟩,r.trans h'⟩

private theorem left (arm : Covered c a s t x) : Covered c (choice a b) s t x := by
  intro j h
  obtain ⟨d,m,r⟩ := arm j h
  exact ⟨_,List.mem_append_left _ m,r.weaken fun _ z => (Bool.or_eq_false_iff.mp z).1⟩

private theorem right (arm : Covered c b s t x) : Covered c (choice a b) s t x := by
  intro j h
  obtain ⟨d,m,r⟩ := arm j h
  exact ⟨_,List.mem_append_right _ m,r.weaken fun _ z => (Bool.or_eq_false_iff.mp z).2⟩

private theorem repeatPath {y : Flow V} (first : Covered c a s t x)
    (again : S1.back x = true) (rest : Covered c (looping a) t u y) :
    Covered c (looping a) s u y := by
  have incoming : ∃ j, observe x = some j ∧ j.again = true := by
    cases x <;> simp [S1.back,observe] at again ⊢
    · rfl
    · rename_i depth
      cases depth <;> first | rfl | contradiction
  obtain ⟨j,hit,back⟩ := incoming
  obtain ⟨d,m,r⟩ := first j hit
  have init := r.back (es := a.edges) (List.mem_filter.mpr ⟨m,back⟩)
  intro k seen
  obtain ⟨e,mem,h⟩ := rest k seen
  obtain ⟨z,_,eq⟩ := List.mem_filterMap.mp mem
  unfold leave at eq
  split at eq
  · contradiction
  · cases eq
    have joined := init.trans h
    rw [idempotent] at joined
    exact ⟨_,mem,joined.weaken fun _ fixed => Bool.or_eq_false_iff.mpr ⟨fixed,fixed⟩⟩

private theorem leavePath (first : Covered c a s t x) (ends : S1.back x = false) :
    Covered c (looping a) s t (unwind x) := by
  intro k seen
  have leaving : ∃ j, observe x = some j ∧ j.again = false ∧ j.outer = k := by
    cases x <;> simp [S1.back,unwind,observe] at seen ends ⊢
    · rename_i depth
      cases depth <;> simp at seen <;> subst k <;> exact ⟨rfl,rfl⟩
    · rename_i depth
      cases depth <;> simp at seen ends <;> subst k <;> exact ⟨rfl,rfl⟩
  obtain ⟨j,hit,done,rfl⟩ := leaving
  obtain ⟨d,m,h⟩ := first j hit
  exact ⟨_,List.mem_filterMap.mpr ⟨_,m,by simp [leave,done]⟩,h.enter a.edges⟩

-- The only per-instruction assumptions are the frame and initialization
-- effects of a successful primitive or returning call. No control-flow
-- summary or back-edge premise is required of a compound statement.
def Valid (c : Layout A n) (p : Program (Store A) V) (h : Hints A V) :
    Code (Store A) V → Prop
  | .act op => ∀ s t, op.run s (.ok t) →
      Holds c (h (.act op)).touched (h (.act op)).change s t
  | .call id enter resume => ∀ s t v g,
      Run p (p.lookup id).body (enter s) t (.ret v) g →
      let f := h (.call id enter resume)
      Holds c f.touched f.change s (resume s t v)
  | .seq a b | .branch _ a b => Valid c p h a ∧ Valid c p h b
  | .loop _ _ body => Valid c p h body
  | _ => True

theorem covers {p : Program (Store A) V} {h : Hints A V}
    {code : Code (Store A) V} {g : Prop} (exec : Run p code s t x g) :
    Valid c p h code → Covered c (scan h code) s t x := by
  induction exec with
  | skip | check | brk | cont =>
    intro _ j eq
    cases eq
    exact ⟨_,List.mem_cons_self,Holds.same⟩
  | cut | error | abort | ret =>
    intro _ _ impossible
    contradiction
  | act step =>
    intro valid j eq
    cases eq
    exact ⟨_,List.mem_cons_self,valid _ _ step⟩
  | seq _ _ leftPath rightPath => exact fun v => through (leftPath v.1) (rightPath v.2)
  | stop _ ends first => exact fun v => stop (first v.1) ends
  | yes _ _ arm => exact fun v => left (arm v.1)
  | no _ _ arm => exact fun v => right (arm v.2)
  | repeatRound _ again _ first rest => exact fun v => repeatPath (first v) again (rest v)
  | leave _ ends first => exact fun v => leavePath (first v) ends
  | call child _ =>
    intro valid j eq
    cases eq
    exact ⟨_,List.mem_cons_self,valid _ _ _ _ child⟩
  | propagate _ _ _ =>
    intro _ j eq
    unfold escape at eq
    split at eq <;> contradiction

def head (c : Layout A n) (es : List Route) : Mask := fun j =>
  (pre es j).eval (c.before j).isSome

def incoming (c : Layout A n) (es : List Route) (e : Route) : Mask := fun j =>
  (e.change j).eval (head c es j)

-- Replace both inputs that used to require external structural summaries.
def layout (c : Layout A n) (a : Plan) : Layout A n :=
  {c with modified := a.touched, incoming := (backs a.edges).map (incoming c a.edges)}

theorem live_iff : live (layout c a) i = true ↔ head c a.edges i = true := by
  rw [live,layout,head,fixed]
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_map]
  constructor
  · rintro ⟨init,h⟩
    exact ⟨init,fun e mem => h _ ⟨e,mem,rfl⟩⟩
  · rintro ⟨init,h⟩
    exact ⟨init,fun _ ⟨e,mem,eq⟩ => eq ▸ h e mem⟩

theorem fresh_iff : i ∈ fresh (layout c a) ↔
    i < c.width ∧ a.touched i = true ∧ (c.before i).isSome = true ∧
      ∀ e ∈ backs a.edges, (e.change i).eval (c.before i).isSome = true := by
  rw [mem_fresh,live_iff,head,pre_iff]
  rfl

variable {ρ : Valuation A} {start : Store A}

private theorem defined_at_head (init : Initial (layout c a) ρ start)
    (state : AtHead (layout c a) ρ s) (hi : i < c.width)
    (bit : head c a.edges i = true) : Good c s i := by
  have visible := live_iff.mpr bit
  cases m : a.touched i with
  | true =>
    obtain ⟨x,h,wf,_⟩ := state.arbitrary i (mem_fresh.mpr ⟨hi,m,visible⟩)
    exact ⟨x,h,wf⟩
  | false =>
    obtain ⟨j,hj⟩ := (intersection.mp visible).1
    exact ⟨_,state.unchanged i hi m j hj,(init i hi j hj).2⟩

-- Slice lengths are a separate type-specific frame rule. This theorem
-- derives the other two BackEdge premises from the executed round.
theorem backedge {p : Program (Store A) V} {h : Hints A V}
    {code : Code (Store A) V} {g : Prop}
    (exec : Run p code s t x g) (again : S1.back x = true)
    (valid : Valid c p h code)
    (init : Initial (layout c (scan h code)) ρ start)
    (state : AtHead (layout c (scan h code)) ρ s)
    (size : ∀ j, j < c.width → c.slice j = true → ∀ u v,
      s j = some u → t j = some v → c.len v = c.len u) :
    BackEdge (layout c (scan h code)) s t := by
  have incomingJump : ∃ j, observe x = some j ∧ j.again = true := by
    cases x <;> simp [S1.back,observe] at again ⊢
    · rfl
    · rename_i depth
      cases depth <;> first | rfl | contradiction
  obtain ⟨j,observed,b⟩ := incomingJump
  obtain ⟨d,mem,r⟩ := covers exec valid j observed
  have edge : (⟨j,d⟩ : Route) ∈ backs (scan h code).edges := List.mem_filter.mpr ⟨mem,b⟩
  exact ⟨r.frame,⟨_,List.mem_map.mpr ⟨_,edge,rfl⟩,fun k hk =>
    r.init k hk _ (defined_at_head init state hk)⟩,size⟩

namespace Controls

private def erase : Op (Store Nat) :=
  .checked fun s => .ok (fun i => if i = 0 then none else s i)

private def hints : Hints Nat Nat := fun _ =>
  ⟨fun i => i == 0,fun i => if i = 0 then .kill else .keep⟩

private def base : Layout Nat 1 where
  width := 2
  before _ := some 0
  modified := untouch
  incoming := []
  wf _ _ := True
  slice _ := false
  len _ := 0

private def inner : Code (Store Nat) Nat :=
  .loop (fun _ => True) (measureOrder (fun _ => 0))
    (.branch (fun _ => true) (.seq (.act erase) (.cont 1)) (.brk 0))

private def round : Code (Store Nat) Nat :=
  .seq inner (.branch (fun _ => true) .skip (.brk 0))

-- The inner continue targets the outer loop. Its consumed slot is lost
-- even though the other arm exits the inner loop with both slots intact.
theorem killed : live (layout base (scan hints round)) 0 = false ∧
    output (layout base (scan hints round)) 0 = none ∧
    output (layout base (scan hints round)) 1 = some 0 := by
  exact ⟨rfl,rfl,rfl⟩

private def before : Store Nat := fun _ => some 4
private def after : Store Nat := fun i => if i = 0 then none else some 4

private theorem checked (p : Program (Store Nat) Nat) : Valid base p hints round := by
  refine ⟨⟨⟨?_,trivial⟩,trivial⟩,trivial,trivial⟩
  intro s t exec
  change Except.ok (fun i => if i = 0 then none else s i) = Except.ok t at exec
  cases exec
  constructor
  · intro j _ unchanged
    change (j == 0) = false at unchanged
    exact if_neg (by simpa using unchanged)
  · intro j _ b input liveBit
    change (if j = 0 then Bit.kill else .keep).eval b = true at liveBit
    split at liveBit
    · contradiction
    · rename_i ne
      obtain ⟨v,h,wf⟩ := input liveBit
      exact ⟨v,(if_neg ne).trans h,wf⟩

private theorem trace (p : Program (Store Nat) Nat) :
    Run p round before after (.cont 0) (True ∧ True ∧ True) := by
  apply Run.stop (x := .cont 0) _ (by simp)
  exact .leave (.yes rfl (.seq (.act rfl) .cont)) rfl

theorem accepted (p : Program (Store Nat) Nat) :
    BackEdge (layout base (scan hints round)) before after := by
  have init : Initial (layout base (scan hints round)) (fun _ => 4) before := by
    intro _ _ _ _
    exact ⟨rfl,trivial⟩
  exact backedge (trace p) rfl (checked p) init (entry init)
    (fun _ _ h => by contradiction)

-- Taking the intersection over normal fallthrough alone loses the
-- nested continue. That mask claims a value in the now empty slot.
theorem normal_only_rejected :
    ¬ BackEdge {base with modified := (scan hints round).touched, incoming := [fun _ => true]}
      before after := by
  rintro ⟨_,⟨e,mem,valid⟩,_⟩
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨_,eq,_⟩ := valid 0 (by decide) rfl
  contradiction

-- A break targets an exit join, never a back edge at the exited depth.
-- The same kill becomes visible when the enclosing code falls through.
private def breakRound : Code (Store Nat) Nat := .seq (.act erase) (.brk 0)

theorem break_exit :
    live (layout base (scan hints breakRound)) 0 = true ∧
    live (layout base (looping (scan hints breakRound))) 0 = false :=
  ⟨rfl,rfl⟩

-- The outer continue does not itself kill the slot. A preceding inner
-- iteration can do so, and the outer edge must include that possibility.
private def repeated : Code (Store Nat) Nat :=
  .loop (fun _ => True) (measureOrder (fun _ => 0))
    (.branch (fun s => (s 0).isSome) (.seq (.act erase) (.cont 0)) (.cont 1))

theorem earlier_iteration (p : Program (Store Nat) Nat) :
    live (layout base (scan hints repeated)) 0 = false ∧
    Run p repeated before after (.cont 0) ((True ∧ (True ∧ True)) ∧ (True ∧ True)) := by
  refine ⟨rfl,?_⟩
  have step : Run p (.act erase) before after .next True := .act rfl
  have witness : Run p repeated before after (.cont 0)
      (True ∧ (True ∧ True) ∧ (True ∧ True)) :=
    .repeatRound (.yes rfl (.seq step .cont)) rfl (.leave (.no rfl .cont) rfl)
  rwa [and_assoc]

end Controls

end Makoto.S1.Masks
