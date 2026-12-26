import SemanticsFlagRuns

/-! The T32 decoder of SETPAN. Its text first asks `InITBlock`, which reads
PSTATE and four features. The proof splits the run at that call. The first
part ranges over the features and the execution state and keeps PSTATE.IT
symbolic. The second part ranges over the two answers. -/
namespace NiuePay.SemanticsFlagThumb
open SemanticsFlagMachine SemanticsFlagImage SemanticsFlagHeap SemanticsFlagRuns
open SemanticsMachine (Word Val Res Ty Cmp need integer pointer)
open SemanticsFlagQuick (tidy tidy_is quick quick_is fly fly_is perform perform_is two five both by1)
set_option autoImplicit false
set_option maxRecDepth 65536

/-! ### Splitting a run at a call -/

section
variable {σ P R : Type} (m : Model σ P R) (callee : Target σ P R)

def conclude (f : Proc) (n : Nat) (t : Exit) (r : Regfile P R × σ) : Res (Option (Val P) × σ) :=
  match t with
  | .base (.jump l) => travel m callee f n l r.1 r.2
  | .base (.branch c x y) => do
    let v ← integer m.toMemory r.1.vals c
    travel m callee f n (if v = 0 then y else x) r.1 r.2
  | .base (.ret t x) => do
    let v ← integer m.toMemory r.1.vals x
    .ok (some (.int (t.norm v)),r.2)
  | .base .abort => .error .aborted
  | .void => .ok (none,r.2)
  | .retp x => do
    let p ← pointer m.toMemory r.1.vals x
    .ok (some (.ptr p),r.2)

/-- `conclude` with the faster search for a label. -/
noncomputable def finish (f : Proc) (n : Nat) (t : Exit) (r : Regfile P R × σ) : Res (Option (Val P) × σ) :=
  match t with
  | .base (.jump l) => fly m callee f n f.parts l r.1 r.2
  | .base (.branch c x y) => do
    let v ← integer m.toMemory r.1.vals c
    fly m callee f n f.parts (if v = 0 then y else x) r.1 r.2
  | .base (.ret t x) => do
    let v ← integer m.toMemory r.1.vals x
    .ok (some (.int (t.norm v)),r.2)
  | .base .abort => .error .aborted
  | .void => .ok (none,r.2)
  | .retp x => do
    let p ← pointer m.toMemory r.1.vals x
    .ok (some (.ptr p),r.2)

theorem finish_is {f : Proc} (up : SemanticsFlagQuick.ascends f.parts = true) (n : Nat) (t : Exit) :
    finish m callee f n t = conclude m callee f n t := by
  funext r
  unfold finish conclude
  simp only [fly_is m callee up n (List.suffix_refl _)]

theorem along_append (xs ys : List Op) (e : Regfile P R) (s : σ) :
    along m callee (xs ++ ys) e s = along m callee xs e s >>= fun r => along m callee ys r.1 r.2 := by
  induction xs generalizing e s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,along]
    cases step m callee e s x with
    | error => rfl
    | ok r => exact ih r.1 r.2

theorem travel_eq {f : Proc} {n l : Nat} {b : Part} (found : f.parts.find? (fun b => b.label == l) = some b)
    (e : Regfile P R) (s : σ) :
    travel m callee f (n+1) l e s = along m callee b.code e s >>= conclude m callee f n b.exit := by
  simp only [travel,found]
  change (along m callee b.code e s >>= _) = _
  congr 1

/-- Run a block up to a call and continue from the result of that call. -/
theorem through {f : Proc} {n l : Nat} {b : Part} {before rest : List Op} {want : Want} {name : String}
    {args : List Arg} {xs : List (Item P R)} {e e0 : Regfile P R} {s s0 : σ}
    (found : f.parts.find? (fun b => b.label == l) = some b)
    (split : b.code = before ++ .call want name args :: rest)
    (ran : along m callee before e s = .ok (e0,s0)) (values : given m e0 args = .ok xs) :
    travel m callee f (n+1) l e s = callee name xs s0 >>= fun r => keep e0 want r.1 >>= fun e1 =>
      along m callee rest e1 r.2 >>= conclude m callee f n b.exit := by
  rw [travel_eq m callee found,split,along_append,ran]
  change (step m callee e0 s0 (.call want name args) >>= fun r => along m callee rest r.1 r.2) >>= _ = _
  simp only [step,values]
  change ((callee name xs s0 >>= fun r => keep e0 want r.1 >>= fun e1 => .ok (e1,r.2)) >>= _) >>= _ = _
  cases callee name xs s0 with
  | error => rfl
  | ok r =>
    change ((keep e0 want r.1 >>= fun e1 => .ok (e1,r.2)) >>= _) >>= _ = (keep e0 want r.1 >>= _)
    cases keep e0 want r.1 with
    | error => rfl
    | ok => rfl
end

/-! ### The entry block -/

def own (k : Nat) : Option (Val Ref) := some (.ptr ⟨.slot k,0⟩)

/-- Registers and slots of the decoder at its first call. -/
def registers (x : Word) : Regfile Ref Piece where
  vals n := bif n.beq 12 then own 10 else bif n.beq 11 then own 9 else bif n.beq 10 then own 8 else
    bif n.beq 9 then own 7 else bif n.beq 8 then own 6 else bif n.beq 7 then own 5 else bif n.beq 6 then own 4 else
    bif n.beq 5 then own 3 else bif n.beq 4 then own 2 else bif n.beq 3 then own 1 else bif n.beq 2 then own 0 else
      (entry [.val (.int x)] : Regfile Ref Piece).vals n
  raws := (entry [.val (.int x)] : Regfile Ref Piece).raws

def slot (n : Nat) : Option Area := some ⟨n,n,[],false⟩
def frame (x : Word) : List (Option Area) :=
  [slot 4,some ⟨8,8,[⟨0,.int .i64,.word x⟩],false⟩,slot 4,slot 1,slot 4,some ⟨16,8,[],false⟩,slot 1,slot 1,slot 4,
    some ⟨16,8,[],false⟩,slot 8]

def code : List Op := (p4.parts.head?.map (·.code)).getD []
def exit : Exit := (p4.parts.head?.map (·.exit)).getD .void

abbrev Mem (known : Bool) := blocks slotLimit heapLimit known

def closed (known : Bool) (r : SemanticsFlagRuns.Reply) : SemanticsFlagRuns.Reply := r >>= fun r => .ok (r.1,(Mem known).release 0 r.2)

/-- The rest of the decoder after the answer of `InITBlock`. -/
def rest (known : Bool) (x : Word) (r : Option (Val Ref) × Blocks) : SemanticsFlagRuns.Reply :=
  keep (registers x) (.int 13 .i1) r.1 >>= fun e =>
    along (Mem known) (Below known 11) (code.drop 13) e r.2 >>= conclude (Mem known) (Below known 11) p4 399 exit

theorem opened (known : Bool) (x : Word) (g : List Area) (os : List (Option Area)) :
    Run known PanT1 x ⟨g,[],os⟩ =
      closed known (Below known 11 "zInITBlock" [.val (.int 0)] ⟨g,frame x,os⟩ >>= rest known x) := by
  have outer : Run known PanT1 x ⟨g,[],os⟩ = closed known
      (travel (Mem known) (Below known 11) p4 400 1 (entry [.val (.int x)]) ⟨g,[],os⟩) := by kernel_refl
  refine outer.trans (congrArg (closed known) (through (Mem known) (Below known 11) (b := ⟨1,code,exit⟩)
    (before := code.take 12) (rest := code.drop 13) (want := .int 13 .i1) (args := [.int .i32 (.lit 0)])
    (e0 := registers x) (s0 := ⟨g,frame x,os⟩) ?_ ?_ ?_ ?_))
  · kernel_refl
  · kernel_refl
  · kernel_refl
  · kernel_refl

/-! ### The forms that the kernel evaluates -/

noncomputable abbrev Fast (known : Bool) := quick slotLimit heapLimit known

noncomputable def SwiftBelow (known : Bool) (n : Nat) : Target Blocks Ref Piece := fun name xs s =>
  tidy s fun s => perform (Fast known) program steps n name xs s

theorem swift_below : SwiftBelow = Below := by
  funext known n name xs s
  exact (tidy_is ..).trans (by rw [Fast,quick_is,perform_is _ ascending])

noncomputable def swiftRest (known : Bool) (x : Word) (r : Option (Val Ref) × Blocks) : SemanticsFlagRuns.Reply :=
  tidy r.2 fun s => keep (registers x) (.int 13 .i1) r.1 >>= fun e =>
    along (Fast known) (perform (Fast known) program steps 11) (code.drop 13) e s >>=
      finish (Fast known) (perform (Fast known) program steps 11) p4 399 exit

theorem swift_rest : swiftRest = rest := by
  funext known x r
  refine (tidy_is ..).trans ?_
  rw [Fast,quick_is,perform_is _ ascending,finish_is _ _ (by kernel_refl)]
  rfl

noncomputable def swiftClosed (known : Bool) (r : SemanticsFlagRuns.Reply) : SemanticsFlagRuns.Reply :=
  r >>= fun r => .ok (r.1,(Fast known).release 0 r.2)

theorem swift_closed : swiftClosed = closed := by
  funext known r
  unfold swiftClosed closed
  rw [Fast,quick_is]

/-! ### The answer of `InITBlock` -/

/-- Five cases for the four features of AArch64 support. In case `i` feature
`4+i` is the first that is present. In case 4 none is. -/
def set4 (f : Nat → Word) : Nat → Nat → Word
  | 0 => set1 f 4 true
  | 1 => set1 (set1 f 5 true) 4 false
  | 2 => set1 (set1 (set1 f 6 true) 5 false) 4 false
  | 3 => set1 (set1 (set1 (set1 f 7 true) 6 false) 5 false) 4 false
  | _ => set1 (set1 (set1 (set1 f 7 false) 6 false) 5 false) 4 false

/-- The feature that the scratch integer holds after the four queries. -/
def asked (i : Nat) : Int := if i = 4 then 7 else (4 + i : Nat)

/-- Execution state 0 is AArch64, 1 is A32 and 2 is T32. -/
def level (j : Nat) : Word := if j = 0 then 0 else 1
def mode (j : Nat) (thumb : Word) : Word := if j = 0 then thumb else if j = 1 then 0 else 1

/-- Slots that the call leaves dead. -/
def used (i t : Nat) : Nat := (if i = 4 then 99 else 55 + 14*i) + 3*t

/-- The widths through which the text passes its comparison. -/
def passed (b : Word) : Word := Ty.i1.norm (Ty.i1.norm (Ty.i1.norm (Ty.i8.norm (Ty.i1.norm (Ty.i1.norm (Ty.i8.norm
  (Ty.i1.norm b)))))))

/-- IT<3:0> is not zero. -/
def nonzero (it : Word) : Word := passed (Cmp.ne.value ((15 : Word) &&& (it >>> 0)) 0)

section
variable (c z v n el el0 pan event cond it thumb nrw pend : Word) (scratch : Int) (f : Nat → Word) (n0 n1 : Nat)
  (x : Word)

theorem inside (known : Bool) (e : List Field) (os : List (Option Area)) :
    ((List.range 5).map fun i => (List.range 3).map fun j => Below known 11 "zInITBlock" [.val (.int 0)]
      (image c z v n el el0 pan event cond it (mode j thumb) (level j) pend e scratch (set4 f i) 0 [] (frame x) os)) =
    (List.range 5).map fun i => (List.range 3).map fun j =>
      if i = 4 ∧ j = 0 then .error .aborted else
      .ok (some (.int (if j = 2 then nonzero it else 0)),
        image c z v n el el0 pan event cond it (mode j thumb) (level j) pend e (asked i) (set4 f i) 0 [19]
          (frame x ++ dead (used i (j/2))) os) := by
  refine five ?_ ?_ ?_ ?_ ?_ <;>
  · apply by1
    rw [← swift_below]
    kernel_theorem

/-! ### After the answer -/

theorem unpredictable : ((List.range 5).map fun i => [false,true].map fun known => (List.range 8).map fun tag =>
      closed known (rest known x (some (.int 1),image c z v n el el0 pan event cond it thumb nrw pend (record tag)
        scratch f 0 [19] (frame x ++ dead (used i 1)) (strings n0 n1 tag)))) =
    (List.range 5).map fun i => [false,true].map fun _ => (List.range 8).map fun tag =>
      .ok (zero,image c z v n el el0 pan event cond it thumb nrw 1 (notice 7) scratch f 2
        [10,19,26,27] (dead (20 + used i 1 + extra tag)) (thrown 16)) := by
  refine five ?_ ?_ ?_ ?_ ?_ <;> refine both ?_ ?_ <;>
  · apply by1
    rw [← swift_closed,← swift_rest]
    kernel_theorem

theorem undefined : ((List.range 5).map fun i => (List.range 2).map fun t => [false,true].map fun known =>
      (List.range 8).map fun tag =>
      closed known (rest known x (some (.int 0),image c z v n el el0 pan event cond it thumb nrw pend (record tag)
        scratch (set1 f 51 false) 0 [19] (frame x ++ dead (used i t)) (strings n0 n1 tag)))) =
    (List.range 5).map fun i => (List.range 2).map fun t => [false,true].map fun _ => (List.range 8).map fun tag =>
      .ok (zero,image c z v n el el0 pan event cond it thumb nrw 1 (notice 6) 51 (set1 f 51 false) 2
        [10,19,26,27] (dead (38 + used i t + extra tag)) (thrown 17)) := by
  refine five ?_ ?_ ?_ ?_ ?_ <;> refine two ?_ ?_ <;> refine both ?_ ?_ <;>
  · apply by1
    rw [← swift_closed,← swift_rest]
    kernel_theorem

theorem called (known : Bool) (e : List Field) (os : List (Option Area)) :
    ((List.range 5).map fun i => (List.range 2).map fun t => (List.range 4).map fun el =>
      closed known (rest known x (some (.int 0),image c z v n (BitVec.ofNat 64 el) 0 pan event cond it thumb nrw pend e
        scratch (set1 f 51 true) 0 [19] (frame x ++ dead (used i t)) os))) =
    (List.range 5).map fun i => (List.range 2).map fun t => (List.range 4).map fun el =>
      .ok (zero,image c z v n (BitVec.ofNat 64 el) 0 (panned el pan x) event cond it thumb nrw pend e 51
        (set1 f 51 true) 0 (panWrites el) (dead (35 + used i t)) os) := by
  refine five ?_ ?_ ?_ ?_ ?_ <;> refine two ?_ ?_ <;>
  · apply by1
    rw [← swift_closed,← swift_rest]
    kernel_theorem
end

#print axioms finish_is
#print axioms along_append
#print axioms travel_eq
#print axioms through
#print axioms opened
#print axioms swift_below
#print axioms swift_rest
#print axioms swift_closed
#print axioms inside
#print axioms unpredictable
#print axioms undefined
#print axioms called
end NiuePay.SemanticsFlagThumb
