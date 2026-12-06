import audit.NativeProof.DirectEquality
import audit.NativeProof.BinderRead
import Lean.Data.Json.Basic

namespace NativeProof.DirectConstructorSequence
open DirectSequence

/-- The observed Ukehi wire uses arrays, strings, natural-number binder IDs
and a null marker for an absent pattern binder. -/
inductive Wire where
  | str (s : String) | number (n : Nat) | null | nil | cons (head tail : Wire)
  deriving DecidableEq, BEq

def array (xs : List Wire) : Wire := xs.foldr Wire.cons .nil

def ofJson : Nat → Lean.Json → Option Wire
  | 0, _ => none
  | _+1, .str s => some (.str s)
  | _+1, .null => some .null
  | _+1, .num n => return .number (← (Lean.Json.num n).getNat?.toOption)
  | f+1, .arr xs => return array (← xs.toList.mapM (ofJson f))
  | _+1, _ => none

private def entries? : Wire → Option (List Wire)
  | .nil => some []
  | .cons h t => (entries? t).map (h :: ·)
  | _ => none

def entries (j : Wire) : List Wire := (entries? j).getD []

/-- The observer exports every index, replacement, list element and carrier.
Only list operands recurse in the length visitor. -/
inductive Syntax where
  | var (id : Nat)
  | literal (carrier : Wire) (items : List Wire)
  | update (s : Syntax) (index element : Wire)
  | push (s : Syntax) (element : Wire)
  | concat (s t : Syntax)

def app (name : String) (args : List Wire) :=
  array [.str "App", array [.str "Const", .str name], array args]

def Syntax.raw : Syntax → Wire
  | .var id => array [.str "Var", .number id]
  | .literal k vs => array [.str "ListLit",k,array vs]
  | .update s i v => app "Makoto.Seq.update" [s.raw,i,v]
  | .push s v => app "Makoto.Seq.push" [s.raw,v]
  | .concat s t => app "Makoto.Seq.concat" [s.raw,t.raw]

def decode : Nat → Wire → Option Syntax
  | 0, _ => none
  | fuel+1, j => do
    match entries j with
    | [.str "Var", .number id] => return .var id
    | [.str "ListLit", k, vs] => return .literal k (← entries? vs)
    | [.str "App", head, args] =>
      match entries head, entries args with
      | [.str "Const",.str "Makoto.Seq.update"], [s,i,v] => return .update (← decode fuel s) i v
      | [.str "Const",.str "Makoto.Seq.push"], [s,v] => return .push (← decode fuel s) v
      | [.str "Const",.str "Makoto.Seq.concat"], [s,t] => return .concat (← decode fuel s) (← decode fuel t)
      | _, _ => none
    | _ => none

private theorem entries_array (xs : List Wire) : entries? (array xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [array, entries?, ← ih]

def Syntax.depth : Syntax → Nat
  | .var _ | .literal _ _ => 1
  | .update s _ _ | .push s _ => s.depth+1
  | .concat s t => max s.depth t.depth+1

theorem decode_roundtrip (s : Syntax) (fuel : Nat) (enough : s.depth ≤ fuel) :
    decode fuel s.raw = some s := by
  induction s generalizing fuel with
  | var id | literal k vs =>
    cases fuel with
    | zero => simp [Syntax.depth] at enough
    | succ f => simp [Syntax.raw,decode,entries,entries_array]
  | update s i v ih | push s v ih =>
    cases fuel with
    | zero => simp [Syntax.depth] at enough
    | succ f =>
      have h : s.depth ≤ f := Nat.le_of_succ_le_succ enough
      simp [Syntax.raw,decode,entries,entries_array,app,ih f h]
  | concat s t is it =>
    cases fuel with
    | zero => simp [Syntax.depth] at enough
    | succ f =>
      have h := Nat.le_of_succ_le_succ enough
      simp only [Nat.max_le] at h
      simp [Syntax.raw,decode,entries,entries_array,app,is f h.1,it f h.2]

theorem exact_syntax (s t : Syntax) (same : s.raw = t.raw) : s = t := by
  let f := max s.depth t.depth
  have l := decode_roundtrip s f (Nat.le_max_left ..)
  have r := decode_roundtrip t f (Nat.le_max_right ..)
  exact Option.some.inj (l.symm.trans ((congrArg (decode f) same).trans r))

/-- Successful decoding retains the exact observed syntax, including ignored
operands. Fuel exhaustion cannot produce a successful result. -/
def parse (fuel : Nat) (j : Wire) : Option {s : Syntax // s.raw = j} := do
  let s ← decode fuel j
  if h : s.raw = j then return ⟨s,h⟩ else none

/-- Source semantics in the pinned prelude. The arguments skipped by the
length visitor have their original values under the current assignment. -/
def denotation (lists : Nat → List α) (index : Wire → Int) (element : Wire → α) : Syntax → List α
  | .var id => lists id
  | .literal _ vs => vs.map element
  | .update s i v => Makoto.Seq.update (denotation lists index element s) (index i) (element v)
  | .push s v => Makoto.Seq.push (denotation lists index element s) (element v)
  | .concat s t => Makoto.Seq.concat (denotation lists index element s) (denotation lists index element t)

/-- Every visited literal must have the declared element carrier. The
contents of a literal, the update index and the new element are never visited. -/
def skeleton (carrier : Wire) : Syntax → Option (Expr Unit)
  | .var id => some (.var id)
  | .literal k vs => if k = carrier then some (.literal 0 (vs.map fun _ => ())) else none
  | .update s _ _ => return .update (← skeleton carrier s) 0 ()
  | .push s _ => return .push (← skeleton carrier s) ()
  | .concat s t => return .concat (← skeleton carrier s) (← skeleton carrier t)

def unitLists (lists : Nat → List α) (id : Nat) : Lists Unit :=
  (0, (lists id).map fun _ => ())

theorem skeleton_length (k : Wire) (s : Syntax) (e : Expr Unit)
    (ok : skeleton k s = some e) (lists : Nat → List α) (index : Wire → Int) (element : Wire → α) :
    Makoto.Seq.len (source (unitLists lists) e).2 = Makoto.Seq.len (denotation lists index element s) := by
  induction s generalizing e with
  | var =>
    cases ok
    simp [source,denotation,unitLists,Makoto.Seq.len]
  | literal c vs =>
    by_cases h : c = k
    · simp [skeleton,h] at ok
      subst e
      simp [source,denotation,Makoto.Seq.len]
    · simp [skeleton,h] at ok
  | update s i v ih =>
    simp only [skeleton,bind,Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨sub,done,rfl⟩ := ok
    simpa [source,denotation,Makoto.Seq.len_update] using ih sub done
  | push s v ih =>
    simp only [skeleton,bind,Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨sub,done,rfl⟩ := ok
    simp [source,denotation,Makoto.Seq.len_push,ih sub done]
  | concat s t ih it =>
    simp only [skeleton,bind,Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨left,l,right,r,rfl⟩ := ok
    simp [source,denotation,Makoto.Seq.len_concat,ih left l,it right r]

def parsedLength (fuel : Nat) (input : Wire) : Option {s : Syntax // input = app "Makoto.Seq.len" [s.raw]} := do
  let [.str "App",head,args] := entries input | none
  if entries head != [.str "Const",.str "Makoto.Seq.len"] then none else
    let [s] := entries args | none
    let raw ← parse fuel s
    if h : input = app "Makoto.Seq.len" [raw.val.raw] then return ⟨raw.val,h⟩ else none

/-- Read the complete source application and compute its row independently
of the assignment used to interpret it. -/
def read (fuel width : Nat) (carrier : Wire) (rows : Nat → Option Cells) (input : Wire) :
    Option (List Int) := do
  let raw ← parsedLength fuel input
  let e ← skeleton carrier raw.val
  observeLen width rows e

def Agrees (xs : List Int) (lists : Nat → List α) (rows : Nat → Option Cells) :=
  ∀ i r, rows i = some r → r.1 = 0 ∧ r.2.length = xs.length+1 ∧
    value (ScalarDag.getRow r.2) xs = Makoto.Seq.len (lists i)

abbrev Decl := Nat × Wire

def listCarrier (k : Wire) := array [.str "List",k]

/-- Column positions in the verifier trace index the original declarations.
An invalid position refuses before a row can be obtained. -/
def project (ds : List Decl) (positions : List Nat) := positions.mapM (fun i => ds[i]?)

def projectedRows (columns : List Decl) (k : Wire) (id : Nat) : Option Cells := do
  let (d,j) ← columns.zipIdx.find? (fun e => e.1.1 == id)
  if d.2 = listCarrier k then
    return (0,BinderRead.cells (columns.length+1) j)
  else none

def word (k : Wire) (lists : Nat → List α) (other : Decl → Int) (d : Decl) : Int :=
  if d.2 = listCarrier k then Makoto.Seq.len (lists d.1) else other d

theorem projected_agrees (cs : List Decl) (k : Wire) (lists : Nat → List α) (other : Decl → Int) :
    Agrees (cs.map (word k lists other)) lists (projectedRows cs k) := by
  intro id r hr
  unfold projectedRows at hr
  cases hit : cs.zipIdx.find? (fun e => e.1.1 == id) with
  | none => simp [hit] at hr
  | some pair =>
    obtain ⟨d,j⟩ := pair
    have same : d.1 = id := by simpa using List.find?_some hit
    have atJ : cs[j]? = some d := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
    obtain ⟨inRange,atElem⟩ := List.getElem?_eq_some_iff.mp atJ
    by_cases tag : d.2 = listCarrier k
    · simp [hit,tag] at hr
      subst r
      refine ⟨rfl,by simp [BinderRead.cells],?_⟩
      change value (Prefix.rowOf (BinderRead.cells (cs.length+1) j)) _ = _
      have coord : StorageColumns.basis (j+1) = ScalarDag.coordinate j := by
        funext i
        simp [StorageColumns.basis,StorageColumns.writeBasis,StorageColumns.constant,
          StorageColumns.clearTail,ScalarDag.coordinate]
      rw [BinderRead.basis_row _ _ (by omega),coord,ScalarDag.coordinate_value _ _ (by simpa using inRange)]
      simp [atElem,word,tag,same]
    · simp [hit,tag] at hr

private theorem unit_agrees (xs : List Int) (lists : Nat → List α) (rows : Nat → Option Cells)
    (agree : Agrees xs lists rows) : ∀ i r, rows i = some r → Represents xs.length xs (unitLists lists i) r := by
  intro i r hr
  simpa [Represents,unitLists,Makoto.Seq.len] using agree i r hr

theorem checked_length (fuel : Nat) (carrier input : Wire) (xs : List Int) (rows : Nat → Option Cells)
    (r : List Int) (done : read fuel xs.length carrier rows input = some r) :
    ∃ s : Syntax, input = app "Makoto.Seq.len" [s.raw] ∧
      ∀ (lists : Nat → List α) (index : Wire → Int) (element : Wire → α), Agrees xs lists rows →
        value (ScalarDag.getRow r) xs = Makoto.Seq.len (denotation lists index element s) := by
  simp only [read,bind,Option.bind_eq_some_iff] at done
  obtain ⟨parsed,_,e,projected,ran⟩ := done
  refine ⟨parsed.val,parsed.property,?_⟩
  intro lists index element agree
  exact (read_length _ xs _ rows (unit_agrees xs lists rows agree) _ r ran).trans
    (skeleton_length _ _ _ projected lists index element)

def eqInput (a b : Wire) := array [.str "Infix",.str "Eq",a,b]

def parsedEquality (fuel : Nat) (input : Wire) :
    Option {p : Syntax × Syntax // input = eqInput p.1.raw p.2.raw} := do
  let [.str "Infix",.str "Eq",a,b] := entries input | none
  let s ← parse fuel a
  let t ← parse fuel b
  if h : input = eqInput s.val.raw t.val.raw then return ⟨(s.val,t.val),h⟩ else none

/-- The length equality projection applies only to a whole positive premise. -/
def readPremise (fuel : Nat) (carrier input : Wire) (width : Nat) (rows : Nat → Option Cells)
    (arena : DirectEquality.Arena) : Option (DirectEquality.Arena × Nat) := do
  let p ← parsedEquality fuel input
  let l ← skeleton carrier p.val.1
  let r ← skeleton carrier p.val.2
  DirectEquality.lowerPremise width arena rows l r

open ScalarNodes ScalarConstruction StructuralIntern AffineAtom

theorem checked_premise (fuel : Nat) (carrier input : Wire) (xs : List Int) (rows : Nat → Option Cells)
    (s out : DirectEquality.Arena) (id : Nat) (well : WellFormed s) (m : Nat → Bool)
    (good : Good (nonnegative xs) m (DirectEquality.graph s))
    (done : readPremise fuel carrier input xs.length rows s = some (out,id)) :
    ∃ a b : Syntax, input = eqInput a.raw b.raw ∧
      ∀ (lists : Nat → List α) (index : Wire → Int) (element : Wire → α), Agrees xs lists rows →
        denotation lists index element a = denotation lists index element b →
        WellFormed out ∧ ∃ next, Good (nonnegative xs) next (DirectEquality.graph out) ∧
          Extends m next s.nodes.length out.nodes.length ∧ id < out.nodes.length ∧ next id = true := by
  simp only [readPremise,bind,Option.bind_eq_some_iff] at done
  obtain ⟨p,_,a,pa,b,pb,built⟩ := done
  simp only [DirectEquality.lowerPremise,bind,Option.bind_eq_some_iff] at built
  obtain ⟨l,hl,r,hr,last⟩ := built
  split at last
  · contradiction
  · refine ⟨p.val.1,p.val.2,p.property,?_⟩
    intro lists index element agree equal
    have model := unit_agrees xs lists rows agree
    obtain ⟨_,lw,lv⟩ := sequence xs.length xs _ rows model a l hl
    obtain ⟨_,rw,rv⟩ := sequence xs.length xs _ rows model b r hr
    obtain ⟨post,next,gn,ext,valid,truth⟩ :=
      DirectEquality.rows_meaning s out well m xs _ _ good (lw.trans rw.symm) last
    refine ⟨post,next,gn,ext,valid,truth.mpr ?_⟩
    rw [lv,rv,skeleton_length _ _ _ pa lists index element,skeleton_length _ _ _ pb lists index element,equal]

end NativeProof.DirectConstructorSequence
