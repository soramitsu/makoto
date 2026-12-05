import audit.NativeProof.DirectSequenceSource
import audit.NativeProof.ScalarDag
import Makoto.Proof.Seq

namespace NativeProof.DirectSequence
open DirectSequenceSource ScalarDag

/-- Values of the index and element subterms can be arbitrary at a fixed source
assignment. The production visitor only examines their parent list. -/
inductive Expr (α : Type) where
  | var (id : Nat)
  | literal (carrier : Nat) (items : List α)
  | update (s : Expr α) (i : Int) (v : α)
  | push (s : Expr α) (v : α)
  | concat (s t : Expr α)

abbrev Cells := Nat × List Int
abbrev Lists (α : Type) := Nat × List α

def source (env : Nat → Lists α) : Expr α → Lists α
  | .var k => env k
  | .literal tag items => (tag, items)
  | .update s i v => ((source env s).1, Makoto.Seq.update (source env s).2 i v)
  | .push s v => ((source env s).1, Makoto.Seq.push (source env s).2 v)
  | .concat s t => ((source env s).1, Makoto.Seq.concat (source env s).2 (source env t).2)

def constantCells (n : Nat) (v : Int) := v :: List.replicate n 0

def increment : List Int → Option (List Int)
  | [] => none
  | k :: tail => (i128 (k + (if pushOne then 1 else 2))).map (· :: tail)

def lowerSeq (n : Nat) (env : Nat → Option Cells) : Expr α → Option Cells
  | .var k => env k
  | .literal tag items => some (tag, constantCells n (if literalSize then items.length else 0))
  | .update s _ _ => do
    let (tag, r) ← lowerSeq n env s
    return (tag, if keepUpdate then r else constantCells n 0)
  | .push s _ => do
    let (tag, r) ← lowerSeq n env s
    return (tag, ← increment r)
  | .concat s t => do
    let (tag, r) ← lowerSeq n env s
    let (other, q) ← lowerSeq n env t
    if checkConcatCarrier && tag != other then none else
      return (tag, ← zipChecked (fun x y => i128 (if concatAdd then x+y else x-y)) r q)

def observeLen (n : Nat) (env : Nat → Option Cells) (e : Expr α) : Option (List Int) := do
  let (_, r) ← lowerSeq n env e
  return if readLength then r else constantCells n 0

def Represents (n : Nat) (xs : List Int) (val : Lists α) (cells : Cells) : Prop :=
  cells.1 = val.1 ∧ cells.2.length = n+1 ∧ value (getRow cells.2) xs = Makoto.Seq.len val.2

private theorem const_row (n : Nat) (v : Int) : getRow (constantCells n v) = constant v := by
  funext k
  cases k with
  | zero => rfl
  | succ k => simp [getRow, constantCells, constant, List.getElem?_replicate]; split <;> rfl

private theorem zip_len (f : Int → Int → Option Int) (r q out : List Int)
    (ok : zipChecked f r q = some out) : out.length = r.length := by
  induction r generalizing q out with
  | nil => cases ok; rfl
  | cons a r ih =>
    cases q with
    | nil => cases ok; rfl
    | cons b q =>
      simp only [zipChecked, bind, Option.bind_eq_some_iff] at ok
      obtain ⟨_, _, tail, t, eq⟩ := ok
      cases eq
      simp [ih _ _ t]

private theorem increment_value (r out : List Int) (xs : List Int) (ok : increment r = some out) :
    out.length = r.length ∧ value (getRow out) xs = value (getRow r) xs + 1 := by
  cases r with
  | nil => contradiction
  | cons k tail =>
    simp [increment, i128, pushOne] at ok
    obtain ⟨_, rfl⟩ := ok
    have eq : getRow ((k+1)::tail) = plus (getRow (k::tail)) (constant 1) := by
      funext j
      cases j <;> simp [getRow,plus,constant]
    exact ⟨rfl, by rw [eq, val_plus, val_const]⟩

theorem sequence (n : Nat) (xs : List Int) (vals : Nat → Lists α) (rows : Nat → Option Cells)
    (agree : ∀ k r, rows k = some r → Represents n xs (vals k) r)
    (e : Expr α) (out : Cells) (ok : lowerSeq n rows e = some out) :
    Represents n xs (source vals e) out := by
  induction e generalizing out with
  | var k => exact agree k out ok
  | literal tag items =>
    cases ok
    exact ⟨rfl, by simp [constantCells], by simp [literalSize, const_row,val_const,source,Makoto.Seq.len]⟩
  | update s i v ih =>
    simp only [lowerSeq, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨tag,r⟩, h, eq⟩ := ok
    cases eq
    simpa [source,Represents,keepUpdate,Makoto.Seq.len_update] using ih _ h
  | push s v ih =>
    simp only [lowerSeq, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨⟨tag,r⟩, h, out, hr, eq⟩ := ok
    cases eq
    obtain ⟨ht,hw,hv⟩ := ih _ h
    obtain ⟨ow,ov⟩ := increment_value _ _ xs hr
    exact ⟨ht,ow.trans hw, by simpa [source,Makoto.Seq.len_push,hv] using ov⟩
  | concat s t left right =>
    simp only [lowerSeq,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨tag,r⟩, hr, ⟨other,q⟩, hq, joined⟩ := ok
    split at joined
    · contradiction
    · simp only [Option.bind_eq_some_iff] at joined
      obtain ⟨row, hrow, eq⟩ := joined
      cases eq
      obtain ⟨ht,wr,vr⟩ := left _ hr
      obtain ⟨_,wq,vq⟩ := right _ hq
      have op := checked_combine r q row (· + ·) (by rfl) (wr.trans wq.symm) (by simpa [concatAdd] using hrow)
      exact ⟨ht, (zip_len _ _ _ _ hrow).trans wr, by
        change value (getRow row) xs = Makoto.Seq.len (Makoto.Seq.concat _ _)
        rw [show getRow row = plus (getRow r) (getRow q) from op, val_plus, Makoto.Seq.len_concat, vr, vq]⟩

theorem read_length (n : Nat) (xs : List Int) (vals : Nat → Lists α) (rows : Nat → Option Cells)
    (agree : ∀ k r, rows k = some r → Represents n xs (vals k) r)
    (e : Expr α) (r : List Int) (ok : observeLen n rows e = some r) :
    value (getRow r) xs = Makoto.Seq.len (source vals e).2 := by
  simp only [observeLen, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨t,row⟩, h, eq⟩ := ok
  cases eq
  exact (sequence n xs vals rows agree e (t,row) h).2.2

/-- The general binary visitor refuses sequence content equality even for
equal carriers. Only the whole equality-premise visitor invokes int_binary. -/
def premise (whole : Bool) (width : Nat) (left right : Cells) : Option DVal :=
  if !whole then (if wholePositiveOnly then none else some (.prop (.constant true)))
  else if checkPremiseCarrier && left.1 != right.1 then none
  else lower ScalarSource.actual width (if equalLengths then .eq else .ne)
    (.num (getRow left.2)) (.num (getRow right.2))

theorem only_whole (w : Nat) (a b : Cells) : premise false w a b = none := rfl

theorem carriers (a b : Cells) (different : a.1 ≠ b.1) :
    premise true w a b = none := by simp [premise, checkPremiseCarrier, different]

theorem concat_carrier (env : Nat → Option Cells) (a b : Expr α) (left right : Cells)
    (l : lowerSeq n env a = some left) (r : lowerSeq n env b = some right) (diff : left.1 ≠ right.1) :
    lowerSeq n env (.concat a b) = none := by
  simp [lowerSeq,l,r,checkConcatCarrier,diff]

theorem positive_equality (xs : List Int) (a b : Lists α) (left right : Cells) (id : Formula)
    (la : Represents n xs a left) (lb : Represents n xs b right)
    (src : a.2 = b.2) (ok : premise true xs.length left right = some (.prop id)) :
    id.truth xs = true := by
  unfold premise at ok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
  split at ok
  · contradiction
  · have h := binary_sound (.num (getRow left.2)) (.num (getRow right.2)) (.prop id) .eq xs ok
    simpa [math,denote,la.2.2,lb.2.2,src] using h.symm

/-- Starting with the original sequence expressions and their successful
operand visits, a true source equality makes the emitted premise gate true. -/
theorem whole_equality (xs : List Int) (vals : Nat → Lists α) (rows : Nat → Option Cells)
    (agree : ∀ k r, rows k = some r → Represents xs.length xs (vals k) r)
    (s t : Expr α) (left right : Cells) (g : Formula)
    (l : lowerSeq xs.length rows s = some left) (r : lowerSeq xs.length rows t = some right)
    (ok : premise true xs.length left right = some (.prop g))
    (sourceEq : (source vals s).2 = (source vals t).2) : g.truth xs = true :=
  positive_equality xs _ _ left right g (sequence _ _ _ _ agree s left l)
    (sequence _ _ _ _ agree t right r) sourceEq ok

end NativeProof.DirectSequence
