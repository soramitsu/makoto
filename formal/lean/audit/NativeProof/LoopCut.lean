import audit.NativeProof.LoopCutSource

/-! Loop cut facts in an abstract local-slot semantics of rules-1 Core blocks.

At a `while` statement the obligation generator gives a fresh version to each
local of the modified set of the head and body that `ob_init::pre_head` retains
and that has a version, drops the version of every other modified local (or it
was already absent), and keeps every other version and every fact gathered
before the loop (`while_loop` in toolchain/obligations/ob_exec.mkt, ch. 04 §2.6). This module gives conditional results
about a model of that step.

* `block_frame`: for every normally completing derivation `Block σ ss (some σ')`
  of a modeled block, every slot outside the modeled `ModBlock` set is equal in
  `σ` and `σ'` (value and initialization).
* `reach_frame`: the same for the pre-head states after any finite number of
  complete modeled head/body iterations (`Reaches` does not test the truth of
  the condition, so it admits extra iterations), outside the union `Cut` of
  the head and body sets, given `ValidCond c`.
* `cut_simulates`: for an arbitrary target state `s`, a duplicate-free list,
  `Sim ρ0 S σ` and `Scoped S`, assuming `s` equals `σ` outside the list and is
  initialized on each slot the first pass selects, there is a valuation that
  agrees with `ρ0` on binders below `S.next` under which the two-pass cut state
  simulates `s` and is scoped.
* `cut_reaches`: for each reached pre-head state `s` separately, with
  `ValidCond c`, a `Reaches` derivation, a list covering `Cut`, distinctness,
  entry `Sim` and `Scoped`, and initialization of the selected slots at `s`,
  the same conclusion. The valuation depends on `s`: a fresh binder may need
  different values at different iterations (a loop that leaves a value
  unchanged need not).

Scope of the semantics. `Block` is a hand-written relation over
`Nat → Option V`; there is no theorem relating it to the interpreter. It is
meant to admit, for validated 0.1 Core and normal completion, every caller-slot
effect of the interpreter in toolchain/interp (checked by code comparison only). The rules-1
admission scan excludes payload bindings, transfers to outer loops and the
other 0.2 forms. The model observes the value held by a slot, so switching
a whole aggregate between private, borrowed and shared storage on a copy or loan
leaves the observed slot unchanged. A direct recursive fold runs like any
other call. Its eligibility only lifts the default limit on the call depth. An
exclusive loan empties its slot or its place for the time of the call, and
`complete` writes each of them back before it writes the destination. The
written values are
arbitrary, every branch, arm and loop exit is allowed, an assignment or `&mut`
argument may replace its whole root, every ghost step may be skipped, and the
nested steps of an assertion proof may run any number of times. It does not
model faults (an out-of-range bounds check cannot fail here), and the frame
results observe successful blocks only. The generator's `modified_set` also marks the
moved operand of a `return`, so the modeled set is a subset of the marked one;
supplying the abstract `covers` premise from the marked set needs that inclusion
under a slot translation, and Lean itself only uses the supplied premise. The
walks of `modified_set` and `modified_ghost` have a limit on the nesting. At the
limit the generator fails, and `while_loop` stops before it uses the marks.
Binder identities are a counter (`Sym.next`), not the names of
`ob_world::version` with typed carriers; `alloc` cannot fail here.
`preInit` is an arbitrary predicate. The soundness of `ob_init::pre_head`, the
type, slice-length and invariant facts added after the cut, the translation of
the generator's terms into `Sim`, and the choice between checked and erased ghost
execution for entry simulation are outside this module.

The 41 Booleans of `LoopCutSource` are set by `loop_cut.sh` from the presence
of reviewed text snippets in `modified_set` and `rvalue_operands`, in the cut
and allocator of `while_loop` and `alloc_at`, in `fr_program::whole` and in the
validator's loop-condition and move rules. The generator does not validate the
Core that it reads. The front end does so before it writes that Core. Flipping a flag makes this module fail to
compile; that tests the sensitivity of the proof to the flag, not the behavior
of a changed generator, which is never compiled. -/
namespace NativeProof.LoopCut
open LoopCutSource

inductive Operand where
  | copy (l : Nat) | move (l : Nat) | const

inductive Rvalue where
  | use (o : Operand) | coerce (o : Operand) | some (o : Operand)
  | unary (o : Operand) | cast (o : Operand) | binary (a b : Operand)
  | struct (xs : List Operand) | array (xs : List Operand) | replicate (o : Operand)
  | load (root : Nat) | len (root : Nat) | none | variant

inductive Arg where
  | value (o : Operand) | shared (root : Nat) | mutable (root : Nat) | scratch

inductive Ghost where
  | letv (dst : Nat)
  | assertBy (steps : List Ghost) | assertForall (steps : List Ghost)
  | branch (yes no : List Ghost) | cases (arms : List (List Ghost))
  | other

/-- Projected Core statements. An assignment names only the root local of its
place, so its effect is modeled as a write of the whole root; a switch arm
carries its `Some(name)` payload binder, if any. -/
inductive Stmt where
  | letv (dst : Nat) (rv : Rvalue)
  | bounds (dst : Nat) (index : Operand)
  | assign (root : Nat) (src : Operand)
  | call (dst : Option Nat) (args : List Arg)
  | branch (cond : Operand) (yes no : List Stmt)
  | switch (scrutinee : Operand) (arms : List (Option Nat × List Stmt))
  | loop (head : List Stmt) (cond : Operand) (body : List Stmt)
  | ret (value : Option Operand)
  | unreachable
  | ghost (g : Ghost)

/-! ### Concrete semantics -/

abbrev State (V : Type) := Nat → Option V

def update (σ : State V) (l : Nat) (x : Option V) : State V := fun k => if k = l then x else σ k

/-- Reading an operand moves a `Move` local out. -/
def take (σ : State V) : Operand → State V
  | .move l => update σ l none
  | _ => σ

def takeAll (σ : State V) : List Operand → State V
  | [] => σ
  | o :: os => takeAll (take σ o) os

/-- Every operand an rvalue evaluates. -/
def Rvalue.operands : Rvalue → List Operand
  | .use o | .coerce o | .some o | .unary o | .cast o | .replicate o => [o]
  | .binary a b => [a, b]
  | .struct xs | .array xs => xs
  | .load _ | .len _ | .none | .variant => []

def Arg.operands : Arg → List Operand
  | .value o => [o]
  | _ => []

def bind (σ : State V) (payload : Option Nat) (v : V) : State V :=
  match payload with
  | none => σ
  | some l => update σ l (some v)

/-- Projected write-back after a call: each `&mut` argument's root may hold any
value. The interpreter writes back the borrowed place, which may be a field of
the root. -/
inductive WriteBack : State V → List Arg → State V → Prop where
  | nil : WriteBack σ [] σ
  | mutable (v : V) : WriteBack (update σ r (some v)) args σ' → WriteBack σ (.mutable r :: args) σ'
  | value : WriteBack σ args σ' → WriteBack σ (.value o :: args) σ'
  | shared : WriteBack σ args σ' → WriteBack σ (.shared r :: args) σ'
  | scratch : WriteBack σ args σ' → WriteBack σ (.scratch :: args) σ'

/-- Ghost steps, in check mode or erased: each step may be skipped, the nested
steps of an assertion proof may run any number of times (quantifier
instances), a branch or match runs one side or arm, and a ghost `let` that runs
writes its local once. -/
inductive Ghosts : State V → List Ghost → State V → Prop where
  | nil : Ghosts σ [] σ
  | letv (v : V) : Ghosts (update σ d (some v)) gs σ' → Ghosts σ (.letv d :: gs) σ'
  | skip : Ghosts σ gs σ' → Ghosts σ (g :: gs) σ'
  | assertBy : Ghosts σ steps σ1 → Ghosts σ1 (.assertBy steps :: gs) σ' → Ghosts σ (.assertBy steps :: gs) σ'
  | assertForall : Ghosts σ steps σ1 → Ghosts σ1 (.assertForall steps :: gs) σ' →
      Ghosts σ (.assertForall steps :: gs) σ'
  | yes : Ghosts σ a σ1 → Ghosts σ1 gs σ' → Ghosts σ (.branch a b :: gs) σ'
  | no : Ghosts σ b σ1 → Ghosts σ1 gs σ' → Ghosts σ (.branch a b :: gs) σ'
  | arm : arm ∈ arms → Ghosts σ arm σ1 → Ghosts σ1 gs σ' → Ghosts σ (.cases arms :: gs) σ'

/-- `some σ'`: a normal completion; `none`: a `return` or `unreachable`
(faults are not modeled). Values written are arbitrary and every branch, arm
and loop exit is permitted. -/
inductive Block : State V → List Stmt → Option (State V) → Prop where
  | nil : Block σ [] (some σ)
  | letv (v : V) : Block (update (takeAll σ rv.operands) d (some v)) ss out → Block σ (.letv d rv :: ss) out
  | bounds (v : V) : Block (update (take σ i) d (some v)) ss out → Block σ (.bounds d i :: ss) out
  | assign (v : V) : Block (update (take σ src) r (some v)) ss out → Block σ (.assign r src :: ss) out
  | call {σ σ1 : State V} {args : List Arg} {dst : Option Nat} {ss : List Stmt} {out : Option (State V)}
      (v : V) : WriteBack (takeAll σ (args.flatMap Arg.operands)) args σ1 →
      Block (match dst with | none => σ1 | some d => update σ1 d (some v)) ss out →
      Block σ (.call dst args :: ss) out
  | yes : Block (take σ c) a (some σ1) → Block σ1 ss out → Block σ (.branch c a b :: ss) out
  | no : Block (take σ c) b (some σ1) → Block σ1 ss out → Block σ (.branch c a b :: ss) out
  | yesExit : Block (take σ c) a none → Block σ (.branch c a b :: ss) none
  | noExit : Block (take σ c) b none → Block σ (.branch c a b :: ss) none
  | arm {p : Option Nat} {body : List Stmt} {arms : List (Option Nat × List Stmt)} {σ σ1 : State V} {s : Operand}
      {ss : List Stmt} {out : Option (State V)} (v : V) : (p, body) ∈ arms → Block (bind (take σ s) p v) body (some σ1) → Block σ1 ss out →
      Block σ (.switch s arms :: ss) out
  | armExit (v : V) : (p, body) ∈ arms → Block (bind (take σ s) p v) body none →
      Block σ (.switch s arms :: ss) none
  | stop : Block σ head (some σ1) → Block (take σ1 c) ss out → Block σ (.loop head c body :: ss) out
  | again : Block σ head (some σ1) → Block (take σ1 c) body (some σ2) →
      Block σ2 (.loop head c body :: ss) out → Block σ (.loop head c body :: ss) out
  | headExit : Block σ head none → Block σ (.loop head c body :: ss) none
  | bodyExit : Block σ head (some σ1) → Block (take σ1 c) body none → Block σ (.loop head c body :: ss) none
  | ret : Block σ (.ret o :: ss) none
  | unreachable : Block σ (.unreachable :: ss) none
  | ghost : Ghosts σ [g] σ1 → Block σ1 ss out → Block σ (.ghost g :: ss) out

/-! ### The generator's `modified_set` -/

/-- `op`: a moved operand. -/
def opMoves : Operand → List Nat
  | .move l => if opMove then [l] else []
  | _ => []

/-- The operands that `rvalue_operands` lists for `modified_set`, wildcard included. -/
def rvMoves : Rvalue → List Nat
  | .use o | .coerce o | .some o => if letUse then opMoves o else []
  | .unary o | .cast o => if letUnary then opMoves o else []
  | .binary a b => (if letLeft then opMoves a else []) ++ (if letRight then opMoves b else [])
  | .struct xs | .array xs => if letAggregate then xs.flatMap opMoves else []
  | .replicate o => if letRepeat then opMoves o else []
  | _ => []

inductive GhostMod : Nat → Ghost → Prop where
  | letv : ghostLet = true → GhostMod d (.letv d)
  | assertBy : ghostProof = true → g ∈ steps → GhostMod l g → GhostMod l (.assertBy steps)
  | assertForall : ghostProof = true → g ∈ steps → GhostMod l g → GhostMod l (.assertForall steps)
  | yes : ghostThen = true → g ∈ a → GhostMod l g → GhostMod l (.branch a b)
  | no : ghostElse = true → g ∈ b → GhostMod l g → GhostMod l (.branch a b)
  | arm : ghostArms = true → arm ∈ arms → g ∈ arm → GhostMod l g → GhostMod l (.cases arms)

mutual
  inductive Mod : Nat → Stmt → Prop where
    | letDst : LoopCutSource.letDst = true → Mod d (.letv d rv)
    | letOperand : l ∈ rvMoves rv → Mod l (.letv d rv)
    | boundsDst : LoopCutSource.boundsDst = true → Mod d (.bounds d i)
    | boundsIndex : boundsIndex = true → l ∈ opMoves i → Mod l (.bounds d i)
    | assignRoot : LoopCutSource.assignRoot = true → Mod r (.assign r src)
    | assignSrc : assignSrc = true → l ∈ opMoves src → Mod l (.assign r src)
    | callDst : LoopCutSource.callDst = true → Mod d (.call (some d) args)
    | callValue : callValue = true → .value o ∈ args → l ∈ opMoves o → Mod l (.call dst args)
    | callMut : LoopCutSource.callMut = true → .mutable r ∈ args → Mod r (.call dst args)
    | branchCond : ifCond = true → l ∈ opMoves c → Mod l (.branch c a b)
    | yes : ifThen = true → ModBlock l a → Mod l (.branch c a b)
    | no : ifElse = true → ModBlock l b → Mod l (.branch c a b)
    | scrutinee : switchScrutinee = true → l ∈ opMoves s → Mod l (.switch s arms)
    | payload : switchPayload = true → (some l, body) ∈ arms → Mod l (.switch s arms)
    | arm : switchArms = true → (p, body) ∈ arms → ModBlock l body → Mod l (.switch s arms)
    | loopCond : whileCond = true → l ∈ opMoves c → Mod l (.loop head c body)
    | loopHead : whileHead = true → ModBlock l head → Mod l (.loop head c body)
    | loopBody : whileBody = true → ModBlock l body → Mod l (.loop head c body)
    | ghost : stmtGhost = true → GhostMod l g → Mod l (.ghost g)
  inductive ModBlock : Nat → List Stmt → Prop where
    | here : Mod l s → ModBlock l (s :: ss)
    | later : ModBlock l ss → ModBlock l (s :: ss)
end

/-! ### Frame theorems -/

private theorem update_other {σ : State V} (h : k ≠ l) : update σ l x k = σ k := by
  simp [update, h]

private theorem take_other {σ : State V} {o : Operand} (h : k ∉ opMoves o) (hm : opMove = true) :
    take σ o k = σ k := by
  cases o with
  | move l => simp [opMoves, hm] at h; simp [take, update, h]
  | copy | const => rfl

private theorem takeAll_other {σ : State V} {os : List Operand} (h : ∀ o ∈ os, k ∉ opMoves o)
    (hm : opMove = true) : takeAll σ os k = σ k := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih =>
    simp only [takeAll]
    rw [ih (fun o' m => h o' (List.mem_cons_of_mem _ m)), take_other (h o (List.mem_cons_self ..)) hm]

/-- Every moved operand of an rvalue is in its part of the modified set. -/
private theorem rvMoves_complete {rv : Rvalue} {o : Operand} (mo : o ∈ rv.operands) (ko : k ∈ opMoves o) :
    k ∈ rvMoves rv := by
  cases rv with
  | use a | coerce a | some a =>
    simp only [Rvalue.operands, List.mem_singleton] at mo; subst mo
    simp only [rvMoves, if_pos (show letUse = true by decide)]; exact ko
  | unary a | cast a =>
    simp only [Rvalue.operands, List.mem_singleton] at mo; subst mo
    simp only [rvMoves, if_pos (show letUnary = true by decide)]; exact ko
  | replicate a =>
    simp only [Rvalue.operands, List.mem_singleton] at mo; subst mo
    simp only [rvMoves, if_pos (show letRepeat = true by decide)]; exact ko
  | binary a b =>
    simp only [rvMoves, if_pos (show letLeft = true by decide), if_pos (show letRight = true by decide),
      List.mem_append]
    simp only [Rvalue.operands, List.mem_cons, List.not_mem_nil, or_false] at mo
    rcases mo with rfl | rfl
    · exact .inl ko
    · exact .inr ko
  | struct xs | array xs =>
    simp only [rvMoves, if_pos (show letAggregate = true by decide)]
    exact List.mem_flatMap.mpr ⟨o, mo, ko⟩
  | load | len | none | variant => simp [Rvalue.operands] at mo

private theorem ghosts_frame {σ σ' : State V} {gs : List Ghost} (run : Ghosts σ gs σ') (k : Nat) :
    (∀ g ∈ gs, ¬ GhostMod k g) → σ' k = σ k := by
  induction run with
  | nil => intro _; rfl
  | letv _ _ ih =>
    intro outside
    rw [ih (fun g m => outside g (List.mem_cons_of_mem _ m)),
      update_other (fun e => outside _ (List.mem_cons_self ..) (by subst e; exact .letv (by decide)))]
  | skip _ ih => intro outside; exact ih (fun g m => outside g (List.mem_cons_of_mem _ m))
  | assertBy _ _ ih1 ih2 =>
    intro outside
    rw [ih2 outside, ih1 (fun g m e => outside _ (List.mem_cons_self ..) (.assertBy (by decide) m e))]
  | assertForall _ _ ih1 ih2 =>
    intro outside
    rw [ih2 outside, ih1 (fun g m e => outside _ (List.mem_cons_self ..) (.assertForall (by decide) m e))]
  | yes _ _ ih1 ih2 =>
    intro outside
    rw [ih2 (fun g m => outside g (List.mem_cons_of_mem _ m)),
      ih1 (fun g m e => outside _ (List.mem_cons_self ..) (.yes (by decide) m e))]
  | no _ _ ih1 ih2 =>
    intro outside
    rw [ih2 (fun g m => outside g (List.mem_cons_of_mem _ m)),
      ih1 (fun g m e => outside _ (List.mem_cons_self ..) (.no (by decide) m e))]
  | arm member _ _ ih1 ih2 =>
    intro outside
    rw [ih2 (fun g m => outside g (List.mem_cons_of_mem _ m)),
      ih1 (fun g m e => outside _ (List.mem_cons_self ..) (.arm (by decide) member m e))]

private theorem writeBack_frame {σ σ' : State V} {args : List Arg} (run : WriteBack σ args σ') (k : Nat) :
    (∀ r, .mutable r ∈ args → k ≠ r) → σ' k = σ k := by
  induction run with
  | nil => intro _; rfl
  | @mutable _ r _ _ _ _ ih =>
    intro outside
    rw [ih (fun r' m => outside r' (List.mem_cons_of_mem _ m)), update_other (outside r (List.mem_cons_self ..))]
  | value _ ih | shared _ ih | scratch _ ih =>
    intro outside; exact ih (fun r' m => outside r' (List.mem_cons_of_mem _ m))

private theorem block_frame_aux {σ : State V} {ss : List Stmt} {out : Option (State V)} (run : Block σ ss out)
    (k : Nat) : ∀ σ', out = some σ' → ¬ ModBlock k ss → σ' k = σ k := by
  induction run with
  | nil => intro σ' hout _; cases hout; rfl
  | letv _ _ ih =>
    intro σ' hout outside
    rw [ih σ' hout (fun m => outside (.later m)),
      update_other (fun e => outside (.here (by subst e; exact .letDst (by decide))))]
    exact takeAll_other (fun o mo ko => outside (.here (.letOperand (rvMoves_complete mo ko)))) (by decide)
  | bounds _ _ ih =>
    intro σ' hout outside
    rw [ih σ' hout (fun m => outside (.later m)),
      update_other (fun e => outside (.here (by subst e; exact .boundsDst (by decide))))]
    exact take_other (fun m => outside (.here (.boundsIndex (by decide) m))) (by decide)
  | assign _ _ ih =>
    intro σ' hout outside
    rw [ih σ' hout (fun m => outside (.later m)),
      update_other (fun e => outside (.here (by subst e; exact .assignRoot (by decide))))]
    exact take_other (fun m => outside (.here (.assignSrc (by decide) m))) (by decide)
  | @call σ σ1 args dst ss out v back _ ih =>
    intro σ' hout outside
    rw [ih σ' hout (fun m => outside (.later m))]
    have moved : takeAll σ (args.flatMap Arg.operands) k = σ k := by
      apply takeAll_other _ (by decide)
      intro o mo ko
      obtain ⟨a, ma, oa⟩ := List.mem_flatMap.mp mo
      cases a with
      | value o' =>
        simp only [Arg.operands, List.mem_singleton] at oa
        subst oa
        exact outside (.here (.callValue (by decide) ma ko))
      | shared | mutable | scratch => simp [Arg.operands] at oa
    have written := writeBack_frame back k (fun r m e => outside (.here (by subst e; exact .callMut (by decide) m)))
    cases dst with
    | none => exact written.trans moved
    | some d =>
      exact (update_other (fun e => outside (.here (by subst e; exact .callDst (by decide))))).trans
        (written.trans moved)
  | yes _ _ ih1 ih2 =>
    intro σ' hout outside
    rw [ih2 σ' hout (fun m => outside (.later m)), ih1 _ rfl (fun m => outside (.here (.yes (by decide) m)))]
    exact take_other (fun m => outside (.here (.branchCond (by decide) m))) (by decide)
  | no _ _ ih1 ih2 =>
    intro σ' hout outside
    rw [ih2 σ' hout (fun m => outside (.later m)), ih1 _ rfl (fun m => outside (.here (.no (by decide) m)))]
    exact take_other (fun m => outside (.here (.branchCond (by decide) m))) (by decide)
  | yesExit | noExit | armExit | headExit | bodyExit | ret | unreachable => intro σ' hout; cases hout
  | @arm p body arms σ s σ1 ss out v member _ _ ih1 ih2 =>
    intro σ' hout outside
    rw [ih2 σ' hout (fun m => outside (.later m)), ih1 _ rfl (fun m => outside (.here (.arm (by decide) member m)))]
    cases p with
    | none => exact take_other (fun m => outside (.here (.scrutinee (by decide) m))) (by decide)
    | some l =>
      simp only [bind]
      rw [update_other (fun e => outside (.here (by subst e; exact .payload (by decide) member)))]
      exact take_other (fun m => outside (.here (.scrutinee (by decide) m))) (by decide)
  | stop _ _ ih1 ih2 =>
    intro σ' hout outside
    rw [ih2 σ' hout (fun m => outside (.later m)), take_other (fun m => outside (.here (.loopCond (by decide) m)))
      (by decide), ih1 _ rfl (fun m => outside (.here (.loopHead (by decide) m)))]
  | again _ _ _ ih1 ih2 ih3 =>
    intro σ' hout outside
    rw [ih3 σ' hout outside, ih2 _ rfl (fun m => outside (.here (.loopBody (by decide) m))),
      take_other (fun m => outside (.here (.loopCond (by decide) m))) (by decide),
      ih1 _ rfl (fun m => outside (.here (.loopHead (by decide) m)))]
  | ghost run _ ih =>
    intro σ' hout outside
    rw [ih σ' hout (fun m => outside (.later m))]
    exact ghosts_frame run k (fun g' m e => by
      rcases List.mem_singleton.mp m with rfl
      exact outside (.here (.ghost (by decide) e)))

/-- Every normal completion of a modeled block leaves the slots outside the
modeled effect set `ModBlock` unchanged (value and initialization). -/
theorem block_frame {σ σ' : State V} {ss : List Stmt} (run : Block σ ss (some σ')) (k : Nat)
    (outside : ¬ ModBlock k ss) : σ' k = σ k :=
  block_frame_aux run k σ' rfl outside

/-- Modeled states at the loop head after zero or more complete iterations
(head, condition read, body). The condition's truth is never tested, so extra
iterations are admitted. -/
inductive Reaches (head : List Stmt) (c : Operand) (body : List Stmt) : State V → State V → Prop where
  | start : Reaches head c body σ σ
  | iterate {s s1 s2 : State V} : Reaches head c body σ s → Block s head (some s1) → Block (take s1 c) body (some s2) →
      Reaches head c body σ s2

/-- Model of the loop cut set, `modified_set` of the head and of the body.
The marked set also contains the moved operand of a `return`. -/
def Cut (head body : List Stmt) (l : Nat) : Prop :=
  (cutHead = true ∧ ModBlock l head) ∨ (cutBody = true ∧ ModBlock l body)

/-- A non-moving loop condition, a premise. By code inspection validation
supplies it. The front end validates the program before the generator reads it,
a round of `flow` requires type `bool`, `bool` is a Copy type, and a `Move` of a
Copy-typed local is refused (toolchain/validate). The flags record those snippets. -/
def ValidCond (c : Operand) : Prop :=
  validated = true → condIsBool = true → boolIsCopy = true → copyMoveRefused = true → ∀ l, c ≠ .move l

theorem reach_frame {head body : List Stmt} {c : Operand} {σ s : State V} (reach : Reaches head c body σ s)
    (valid : ValidCond c) (k : Nat) (outside : ¬ Cut head body k) : s k = σ k := by
  induction reach with
  | start => rfl
  | @iterate s s1 s2 _ h b ih =>
    have cond : take s1 c k = s1 k := by cases c with
      | move l => exact absurd rfl (valid (by decide) (by decide) (by decide) (by decide) l)
      | copy | const => rfl
    rw [block_frame b k (fun m => outside (.inr ⟨by decide, m⟩)), cond,
      block_frame h k (fun m => outside (.inl ⟨by decide, m⟩)), ih]

/-! ### The cut state -/

/-- A binder valuation; binder identities come from one increasing counter. -/
abbrev Valuation (V : Type) := Nat → V

def Below (n : Nat) (f : Valuation V → α) : Prop := ∀ ρ ρ', (∀ b < n, ρ b = ρ' b) → f ρ = f ρ'

/-- Model of the part of the generator's symbolic state the cut changes: facts carried
over from before the loop, the current version of each local, and an abstract
binder counter. -/
structure Sym (V : Type) where
  facts : List (Valuation V → Prop)
  cur : Nat → Option (Valuation V → V)
  next : Nat

def Scoped (S : Sym V) : Prop :=
  (∀ f ∈ S.facts, Below S.next f) ∧ ∀ l t, S.cur l = some t → Below S.next t

def Sim (ρ : Valuation V) (S : Sym V) (σ : State V) : Prop :=
  (∀ f ∈ S.facts, f ρ) ∧ ∀ l t, S.cur l = some t → σ l = some (t ρ)

def setCur (S : Sym V) (l : Nat) (x : Option (Valuation V → V)) : Sym V :=
  { S with cur := fun k => if k = l then x else S.cur k }

/-- A modified local gets a fresh version at the cut when it is selected by the
supplied `preInit` (`ob_init::keeps` for the mask that `pre_head` computes) and has a
version before the loop. -/
def chosen (preInit : Nat → Bool) (S : Sym V) (l : Nat) : Bool :=
  (if checkInit then preInit l else true) && (S.cur l).isSome

/-- Model of the first pass of `while_loop` over the modified set, in its order: a
chosen local joins the cut list; any other loses its version. -/
def partition (preInit : Nat → Bool) : Sym V → List Nat → Sym V × List Nat
  | S, [] => (S, [])
  | S, l :: ls =>
    if chosen preInit S l then
      ((partition preInit S ls).1, if pushCut then l :: (partition preInit S ls).2 else (partition preInit S ls).2)
    else partition preInit (if clearUncut then setCur S l none else S) ls

/-- Model of `alloc`: the next counter value becomes the current version. It
is total; `alloc_next` builds a name with `ob_world::version` and can fail. -/
def alloc (S : Sym V) (l : Nat) : Sym V :=
  { (if allocSetsCur then setCur S l (some fun ρ => ρ S.next) else S) with next := S.next + 1 }

def allocAll : Sym V → List Nat → Sym V
  | S, [] => S
  | S, l :: ls => allocAll (alloc S l) ls

/-- Model of the generator's pre-head state before its type, slice-length and invariant
facts are added. -/
def cutState (preInit : Nat → Bool) (S : Sym V) (mods : List Nat) : Sym V :=
  if allocCut then allocAll (partition preInit S mods).1 (partition preInit S mods).2 else (partition preInit S mods).1

private theorem chosen_setCur {S : Sym V} (h : k ≠ l) : chosen preInit (setCur S l x) k = chosen preInit S k := by
  simp [chosen, setCur, h]

/-- What the first pass computes, for a duplicate-free modified set. -/
private theorem partition_spec (preInit : Nat → Bool) (ls : List Nat) : ∀ (S : Sym V), ls.Nodup →
    (partition preInit S ls).1.facts = S.facts ∧ (partition preInit S ls).1.next = S.next ∧
    (∀ k, (partition preInit S ls).1.cur k = if k ∈ ls ∧ chosen preInit S k = false then none else S.cur k) ∧
    (∀ k, k ∈ (partition preInit S ls).2 ↔ k ∈ ls ∧ chosen preInit S k = true) ∧
    (partition preInit S ls).2.Nodup := by
  induction ls with
  | nil => intro S _; simp [partition]
  | cons l ls ih =>
    intro S distinct
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
    by_cases c : chosen preInit S l = true
    · obtain ⟨facts, next, cur, mem, nodup⟩ := ih S distinct
      simp only [partition, c, if_true, if_pos (show pushCut = true by decide)]
      refine ⟨facts, next, fun k => ?_, fun k => ?_, ?_⟩
      · rw [cur k]
        by_cases e : k = l
        · subst e; simp [fresh, c]
        · simp [e]
      · rw [List.mem_cons, mem k]
        by_cases e : k = l
        · subst e; simp [c]
        · simp [e]
      · exact List.nodup_cons.mpr ⟨fun m => fresh ((mem l).mp m).1, nodup⟩
    · simp only [Bool.not_eq_true] at c
      simp only [partition, c, Bool.false_eq_true, if_false, if_pos (show clearUncut = true by decide)]
      obtain ⟨facts, next, cur, mem, nodup⟩ := ih (setCur S l none) distinct
      refine ⟨facts, next, fun k => ?_, fun k => ?_, nodup⟩
      · rw [cur k]
        by_cases e : k = l
        · subst e; simp [fresh, c, setCur]
        · rw [chosen_setCur e]; simp [e, setCur]
      · rw [mem k]
        by_cases e : k = l
        · subst e; simp [fresh, c]
        · simp [e, chosen_setCur e]

private def assign (ρ : Valuation V) (b : Nat) (v : V) : Valuation V := fun k => if k = b then v else ρ k

private theorem assign_older {ρ : Valuation V} : ∀ b' < b, assign ρ b v b' = ρ b' :=
  fun _ h => by simp [assign, Nat.ne_of_lt h]

private theorem alloc_cur_other {S : Sym V} (h : k ≠ l) : (alloc S l).cur k = S.cur k := by
  simp [alloc, setCur, h, allocSetsCur]

/-- One allocation, for a local whose new concrete value is `some v`. -/
private theorem alloc_step {S : Sym V} {ρ0 : Valuation V} {σ : State V} (v : V)
    (sim : Sim ρ0 S σ) (inScope : Scoped S) :
    Sim (assign ρ0 S.next v) (alloc S l) (update σ l (some v)) ∧ Scoped (alloc S l) := by
  simp only [alloc, if_pos (show allocSetsCur = true by decide)]
  refine ⟨⟨fun f hf => ?_, fun k t hk => ?_⟩, fun f hf => ?_, fun k t hk => ?_⟩
  · rw [inScope.1 f hf _ ρ0 assign_older]; exact sim.1 f hf
  · by_cases e : k = l
    · subst e; simp [setCur] at hk; subst hk; simp [update, assign]
    · simp [setCur, e] at hk
      simp only [update, e, if_false]
      rw [inScope.2 k t hk _ ρ0 assign_older]; exact sim.2 k t hk
  · intro ρ ρ' h; exact inScope.1 f hf ρ ρ' (fun b hb => h b (Nat.lt_succ_of_lt hb))
  · intro ρ ρ' h
    by_cases e : k = l
    · subst e; simp [setCur] at hk; subst hk; exact h _ (Nat.lt_succ_self _)
    · simp [setCur, e] at hk; exact inScope.2 k t hk ρ ρ' (fun b hb => h b (Nat.lt_succ_of_lt hb))

/-- The second pass: every local of the cut list receives a fresh binder. -/
private theorem alloc_list (s : State V) (ls : List Nat) :
    ∀ (S : Sym V) (ρ0 : Valuation V) (σ : State V), ls.Nodup → Sim ρ0 S σ → Scoped S →
      (∀ l, l ∉ ls → s l = σ l) → (∀ l ∈ ls, (s l).isSome = true) →
      ∃ ρ, (∀ b < S.next, ρ b = ρ0 b) ∧ Sim ρ (allocAll S ls) s ∧ Scoped (allocAll S ls) := by
  induction ls with
  | nil =>
    intro S ρ0 σ _ sim inScope kept _
    exact ⟨ρ0, fun _ _ => rfl, ⟨sim.1, fun l t h => (kept l (by simp)).trans (sim.2 l t h)⟩, inScope⟩
  | cons l ls ih =>
    intro S ρ0 σ distinct sim inScope kept initialized
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (initialized l (List.mem_cons_self ..))
    obtain ⟨sim1, scoped1⟩ := alloc_step (l := l) v sim inScope
    have kept1 : ∀ k, k ∉ ls → s k = update σ l (some v) k := by
      intro k hk
      by_cases e : k = l
      · subst e; simp [update, hv]
      · simp only [update, e, if_false]; exact kept k (by simp [e, hk])
    obtain ⟨ρ, agree, simR, scopedR⟩ :=
      ih _ _ _ distinct sim1 scoped1 kept1 (fun k hk => initialized k (List.mem_cons_of_mem _ hk))
    refine ⟨ρ, fun b hb => ?_, simR, scopedR⟩
    rw [agree b (Nat.lt_succ_of_lt hb)]
    exact assign_older b hb

/-- Premises: a duplicate-free list, entry `Sim` and `Scoped`, the target `s`
equal to `σ` outside the list, and `s` initialized on every slot the first
pass selects. Conclusion: a valuation agreeing with `ρ0` below `S.next` under
which the two-pass cut state simulates `s` and is scoped. -/
theorem cut_simulates (preInit : Nat → Bool) (mods : List Nat) (distinct : mods.Nodup)
    (S : Sym V) (ρ0 : Valuation V) (σ s : State V)
    (sim : Sim ρ0 S σ) (inScope : Scoped S)
    (kept : ∀ l, l ∉ mods → s l = σ l)
    (initialized : ∀ l ∈ mods, preInit l = true → (S.cur l).isSome = true → (s l).isSome = true) :
    ∃ ρ, (∀ b < S.next, ρ b = ρ0 b) ∧ Sim ρ (cutState preInit S mods) s ∧ Scoped (cutState preInit S mods) := by
  obtain ⟨facts, next, cur, mem, nodup⟩ := partition_spec preInit mods S distinct
  simp only [cutState, if_pos (show allocCut = true by decide)]
  -- The concrete state between the passes: entry values on the cut list, the
  -- reached values elsewhere.
  let σ1 : State V := fun l => if l ∈ (partition preInit S mods).2 then σ l else s l
  have sim1 : Sim ρ0 (partition preInit S mods).1 σ1 := by
    refine ⟨fun f hf => sim.1 f (facts ▸ hf), fun l t h => ?_⟩
    rw [cur l] at h
    by_cases m : l ∈ (partition preInit S mods).2
    · simp only [σ1, m, if_true]
      split at h
      · cases h
      · exact sim.2 l t h
    · simp only [σ1, m, if_false]
      split at h
      · cases h
      · rename_i notCleared
        have out : l ∉ mods := fun lm => by
          cases c : chosen preInit S l
          · exact notCleared ⟨lm, c⟩
          · exact m ((mem l).mpr ⟨lm, c⟩)
        exact (kept l out).trans (sim.2 l t h)
  have scoped1 : Scoped (partition preInit S mods).1 := by
    refine ⟨fun f hf => next ▸ inScope.1 f (facts ▸ hf), fun l t h => ?_⟩
    rw [cur l] at h
    split at h
    · cases h
    · exact next ▸ inScope.2 l t h
  have kept1 : ∀ l, l ∉ (partition preInit S mods).2 → s l = σ1 l := fun l m => by simp [σ1, m]
  have init1 : ∀ l ∈ (partition preInit S mods).2, (s l).isSome = true := by
    intro l m
    obtain ⟨lm, c⟩ := (mem l).mp m
    simp only [chosen, if_pos (show checkInit = true by decide), Bool.and_eq_true] at c
    exact initialized l lm c.1 c.2
  obtain ⟨ρ, agree, simR, scopedR⟩ := alloc_list s _ _ ρ0 σ1 nodup sim1 scoped1 kept1 init1
  exact ⟨ρ, fun b hb => agree b (next ▸ hb), simR, scopedR⟩

/-- In Lean order: given `ValidCond c`, a duplicate-free list `mods` covering
`Cut head body`, entry `Sim ρ0 S σ` and `Scoped S`, a reached state `s`
(`Reaches head c body σ s`) and initialization at `s` of every slot the first
pass selects, there is a valuation `ρ` for this `s`, agreeing with `ρ0` below
`S.next`, under which the cut state (before its type, slice-length and
invariant facts) simulates `s` and is scoped. `mods` may contain more slots
than the modeled set; the marked set also contains a moved `return` operand. -/
theorem cut_reaches {head body : List Stmt} {c : Operand} (valid : ValidCond c)
    (preInit : Nat → Bool) (mods : List Nat) (distinct : mods.Nodup)
    (covers : ∀ l, Cut head body l → l ∈ mods)
    (S : Sym V) (ρ0 : Valuation V) (σ s : State V) (sim : Sim ρ0 S σ) (inScope : Scoped S)
    (reach : Reaches head c body σ s)
    (initialized : ∀ l ∈ mods, preInit l = true → (S.cur l).isSome = true → (s l).isSome = true) :
    ∃ ρ, (∀ b < S.next, ρ b = ρ0 b) ∧ Sim ρ (cutState preInit S mods) s ∧ Scoped (cutState preInit S mods) :=
  cut_simulates preInit mods distinct S ρ0 σ s sim inScope
    (fun l hl => reach_frame reach valid l (fun h => hl (covers l h))) initialized

end NativeProof.LoopCut
