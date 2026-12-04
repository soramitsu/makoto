import audit.NativeProof.RawGround

namespace NativeProof.RawGround
open GroundSource GroundValues GroundTerms

inductive Instruction where
  | fail | known (value : V) | arith (op : Arithmetic) (x y : Int) | pow (i : Int)
  | word (op : BitOp) (w : Nat) (signed : Bool) (x y : Int)
  | less (x y : Int) | equal (a b : V) | inverse (p : Bool)
  | conj (p q : Bool) | disj (p q : Bool) | imp (p q : Bool) | iff (p q : Bool)
  | listLength (s : List Int) | listGet (s : List Int) (i : Int)
  | listSet (s : List Int) (i v : Int) | listSlice (s : List Int) (i j : Int)
  | listPush (s : List Int) (v : Int) | listConcat (s t : List Int) | repeat (n : Nat) (v : Int)

private def asInteger : V → Option Int | .z x => some x | _ => none

/-- This audit covers the ordinary, uncompressed integer-list representation
(total value size ≤4096). Known compressed values have separately checked
mathematical laws in GroundValues; they are outside this raw fragment. -/
def decode : Prim → List V → Instruction
  | .number op,[.z a,.z b] => .arith op a b | .power,[.z v] => .pow v
  | .word op,[.n w,.b s,.z a,.z b] => .word op w s a b
  | .less,[.z a,.z b] => .less a b
  | .eq,[a,b] => if carrier a=carrier b then .equal a b else .fail
  | .not,[.p b] => .inverse b | .decide,[.p b] => .known (.b b)
  | .conjunction,[.p a,.p b] => .conj a b | .disjunction,[.p a,.p b] => .disj a b
  | .implies,[.p a,.p b] => .imp a b | .equiv,[.p a,.p b] => .iff a b
  | .length,[.xs s] => .listLength s | .get,[.xs s,.z i] => .listGet s i
  | .update,[.xs s,.z i,.z v] => .listSet s i v | .subrange,[.xs s,.z i,.z j] => .listSlice s i j
  | .push,[.xs s,.z v] => if s.length+1<4096 then .listPush s v else .fail
  | .concat,[.xs s,.xs t] => if s.length+t.length<4096 then .listConcat s t else .fail
  | .replicate,[.n n,.z v] => if n<4096 then .repeat n v else .fail
  | .list,vs => if vs.length<4096 then
      match vs.mapM asInteger with | some xs => .known (.xs xs) | none => .fail
    else .fail
  | _,_ => .fail

private def lifted (tag : α → V) (e : Expr α) : Expr (Option V) := .bind e (fun x => .literal (some (tag x)))

def emit : Instruction → Expr (Option V)
  | .fail => .literal none | .known v => .literal (some v)
  | .arith op a b => lifted .z (.number op (.literal a) (.literal b))
  | .pow x => lifted .z (.power (.literal x))
  | .word op n s x y => lifted .z (.word op (.literal n) (.literal s) (.literal x) (.literal y))
  | .less x y => lifted .p (.less (.literal x) (.literal y))
  | .equal x y => lifted .p (.equals (.literal x) (.literal y))
  | .inverse b => lifted .p (.neg (.literal b))
  | .conj p q => lifted .p (.conjunction (.literal p) (.literal q))
  | .disj p q => lifted .p (.disjunction (.literal p) (.literal q))
  | .imp p q => lifted .p (.implies (.literal p) (.literal q))
  | .iff p q => lifted .p (.equals (.literal p) (.literal q))
  | .listLength s => lifted .z (.length (.literal s))
  | .listGet s i => lifted .z (.get (.literal s) (.literal i))
  | .listSet s i v => lifted .xs (.set (.literal s) (.literal i) (.literal v))
  | .listSlice s i j => lifted .xs (.subrange (.literal s) (.literal i) (.literal j))
  | .listPush s v => lifted .xs (.push (.literal s) (.literal v))
  | .listConcat s t => lifted .xs (.concat (.literal s) (.literal t))
  | .repeat n v => lifted .xs (.replicate (.literal n) (.literal v))

def sourceInstruction : Instruction → Option V
  | .fail => none | .known v => some v
  | .arith op a b => some (.z (GroundValues.arith op a b)) | .pow x => some (.z (Makoto.pow2 x))
  | .word op w s x y => some (.z (GroundWord.prelude op w s x y)) | .less x y => some (.p (decide (x<y)))
  | .equal x y => some (.p (decide (x=y))) | .inverse b => some (.p (!b))
  | .conj p q => some (.p (p && q)) | .disj p q => some (.p (p || q))
  | .imp p q => some (.p (!p || q)) | .iff p q => some (.p (decide (p=q)))
  | .listLength s => some (.z (Makoto.Seq.len s)) | .listGet s i => some (.z (Makoto.Seq.get s i))
  | .listSet s i v => some (.xs (Makoto.Seq.update s i v))
  | .listSlice s i j => some (.xs (Makoto.Seq.subrange s i j))
  | .listPush s v => some (.xs (Makoto.Seq.push s v)) | .listConcat s t => some (.xs (Makoto.Seq.concat s t))
  | .repeat n v => some (.xs (List.replicate n v))

def hostInstruction (cap : Nat) : Instruction → Option V
  | .fail => none | .known v => some v
  | .arith op a b => (number op a b).map .z | .pow x => (power x).map .z
  | .word op w s x y => (wordEval op w s x y).map .z | .less x y => some (.p (GroundSource.compare .lt x y))
  | .equal x y => some (.p (decide (x=y))) | .inverse b => some (.p (!b))
  | .conj p q => some (.p (p && q)) | .disj p q => some (.p (p || q))
  | .imp p q => some (.p (!p || q)) | .iff p q => some (.p (decide (p=q)))
  | .listLength s => some (.z s.length)
  | .listGet s i => if s.length≤cap then some (.z (read cap s i)) else none
  | .listSet s i v => if s.length≤cap then some (.xs (update cap s i v)) else none
  | .listSlice s i j => some (.xs (slice s i j)) | .listPush s v => some (.xs (s++[v]))
  | .listConcat s t => some (.xs (s++t)) | .repeat n v => some (.xs (List.replicate n v))

theorem reify_source (ins : Instruction) : meaning (emit ins)=sourceInstruction ins := by cases ins <;> rfl

private theorem mayFail (x : Option α) (tag : α → V) :
    ((x.bind (fun t => some (some (tag t)))).join)=x.map tag := by cases x <;> rfl

theorem reify_host (cap : Nat) (ins : Instruction) : (run cap (emit ins)).join=hostInstruction cap ins := by
  cases ins with
  | arith op a b => exact mayFail (number op a b) _
  | pow x => exact mayFail (power x) _
  | word op w s x y => exact mayFail (wordEval op w s x y) _
  | listGet s i | listSet s i _ =>
    by_cases bound : s.length≤cap <;> simp [emit,lifted,run,hostInstruction,guard,bound] <;> rfl
  | conj p q | disj p q | imp p q => cases p <;> rfl
  | _ => rfl

abbrev Code (α : Type) := Expr (Option α)
private def sequence (x : Code α) (k : α → Code β) : Code β :=
  .bind x (fun v => match v with | none => .literal none | some y => k y)
def compiler : Algebra Code where
  pure x := .literal (some x)
  stop := .literal none
  bind := sequence
  primitive op args := emit (decode op args)

def evaluator (prim : Instruction → Option V) : Algebra Option where
  pure := some
  stop := none
  bind := Option.bind
  primitive op args := prim (decode op args)

private def project (cap : Nat) (x : Code α) := (run cap x).join
private theorem project_sequence (cap : Nat) (x : Code α) (k : α → Code β) :
    project cap (sequence x k)=(project cap x).bind (fun a => project cap (k a)) := by
  unfold project sequence; rw [run]
  cases h : run cap x with
  | none => rfl
  | some u => cases u <;> rfl

private theorem meaning_sequence (x : Code α) (k : α → Code β) :
    meaning (sequence x k)=(meaning x).bind (fun a => meaning (k a)) := by
  unfold sequence; rw [meaning]; cases h : meaning x <;> rfl

theorem compiled_projection (cap : Nat) (f : Nat) (t : Raw) (ρ : Env) :
    (run cap (machine (M := Code) compiler f t ρ)).join=machine (evaluator (hostInstruction cap)) f t ρ := by
  apply constructor_transfer (fun e => project cap e)
  exact ⟨fun _ => rfl,rfl,project_sequence cap,fun op args => reify_host cap (decode op args)⟩

theorem source_projection (f : Nat) (t : Raw) (ρ : Env) :
    meaning (machine (M := Code) compiler f t ρ)=machine (evaluator sourceInstruction) f t ρ := by
  apply constructor_transfer (fun e => meaning e)
  exact ⟨fun _ => rfl,rfl,meaning_sequence,fun op args => reify_source (decode op args)⟩

theorem raw_acceptance (cap f : Nat) (t : Raw) (ρ : Env) (v : V)
    (ok : machine (evaluator (hostInstruction cap)) f t ρ=some v) :
    machine (evaluator sourceInstruction) f t ρ=some v := by
  rw [←compiled_projection] at ok
  rw [←source_projection]
  cases hv : run cap (machine (M := Code) compiler f t ρ) with
  | none => simp [hv] at ok
  | some out => simp only [hv,Option.join_some] at ok; exact (closed _ _ _ hv).trans ok

end NativeProof.RawGround
