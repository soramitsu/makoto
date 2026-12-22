import NestedLoanViews

/-! A callee sees an array for a slice, even when the referent is a
whole vector. Its return length must match the entry length. Write-back
uses the original vector capacity. Ordinary mutable references accept
any readable replacement, subject to fixed array sizes and the separate
static typing condition in NestedLoanTypes. -/
namespace Makoto.S1.Loans.Nested
open Regions

def SameSize (x y : Value) := ∀ xs, x = .array xs → ∃ ys, y = .array ys ∧ ys.length = xs.length

def Reply (entry out : Frame) (l : Loan) : Prop :=
  ∃ x y, entry l.formal = some x ∧ out l.formal = some y ∧
    y.allowed .read = true ∧ SameSize x y

def Replies (ls : List Loan) (entry out : Frame) : Prop :=
  ∀ l ∈ ls, Supported l.place.path ∧ (l.exclusive = true → Reply entry out l)

inductive Exposes : Bool → Value → Value → Prop
  | direct {x} : Exposes false x x
  | slice {c xs} : Exposes true (pack c xs) (.array xs)

inductive Repack : Bool → Value → Value → Value → Prop
  | direct {x y} : Repack false x y y
  | slice {c xs ys} : List.length ys = List.length xs →
      Repack true (pack c xs) (.array ys) (pack c ys)

structure Focus (s : Frame) (l : Loan) (p : Path) (x : Value) : Prop where
  linked : Linked s l.place.path p
  source : ∃ r, s l.place.root = some r ∧ At p r x

def replace (s : Frame) (l : Loan) (p : Path) (x : Value) :=
  setSlot s l.place.root (some (p.put ((s l.place.root).getD .unit) x))

variable {s t out entry : Frame} {l : Loan} {p : Path} {x y u r actual : Value}
  {flag : Bool} {xs : List Value}

theorem Focus.viewed (h : Focus s l p x) (src : s l.place.root = some r) :
    ∃ w, view s l.place = some w ∧ w.value = x ∧
      ∀ z, p.Width z → w.replace z = some (p.put r z) := by
  obtain ⟨q,eq,found⟩ := h.source
  cases src.symm.trans eq
  obtain ⟨w,ok,val,rep⟩ := h.linked.descends (v := ⟨r,some⟩) found
  exact ⟨w,by simpa [view,src] using ok,val,rep⟩

theorem Focus.replay (h : Focus s l p x) (live : x.allowed .read = true)
    (val : Exposes l.asSlice x y) : read s l = some y := by
  obtain ⟨r,src,found⟩ := h.source
  obtain ⟨w,ok,eq,rep⟩ := h.viewed src
  have good := rep x found.width
  generalize b : l.asSlice = flag at val
  cases val with
  | direct => simp [read,readView,ok,eq,live,good,b,guard]
  | @slice c vs => cases c <;>
      simp [read,readView,ok,eq,live,good,b,guard,pack,Value.elems] at *

theorem focus_of_read (form : Supported l.place.path) (seen : read s l = some u) :
    ∃ p x, Focus s l p x ∧ x.allowed .read = true ∧ Exposes l.asSlice x u := by
  obtain ⟨v,got,rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨step,live⟩ := readView_allowed got
  obtain ⟨r,src,down⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨p,link,found⟩ := form.resolve down
  refine ⟨p,v.value,⟨link,r,src,found⟩,live,?_⟩
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp rest
  cases flag : l.asSlice with
  | false =>
    simp only [flag] at tail
    cases tail
    exact .direct
  | true =>
    simp only [flag,if_true] at tail
    obtain ⟨_,elems,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    cases src : v.value <;> rw [src] at elems <;> try contradiction
    · cases elems; exact .slice (c := none)
    · cases elems; exact .slice (c := some _)

theorem Focus.assigns (h : Focus s l p x) (size : p.Width u) :
    assign s l.place u = some (replace s l p u) := by
  obtain ⟨r,src,_⟩ := h.source
  obtain ⟨w,ok,_,rep⟩ := h.viewed src
  have linked := h.linked
  cases ps : l.place.path with
  | nil =>
    rw [ps] at linked
    cases linked
    simp [assign,ps,replace,Path.put]
  | cons => simp [assign,ps,ok,rep u size,replace,src]

theorem Focus.writes (h : Focus s l p x) (conv : Repack l.asSlice x y u)
    (size : p.Width u) : write s l y = some (replace s l p u) := by
  have eq := h.assigns size
  obtain ⟨r,src,_⟩ := h.source
  obtain ⟨w,ok,leaf,_⟩ := h.viewed src
  rcases l with ⟨f,place,ex,flag⟩
  change Repack flag x y u at conv
  cases conv with
  | direct => exact eq
  | @slice c xs ys len =>
    change (do
      let v ← view s place
      let vs ← v.value.elems
      guard (vs.length == ys.length)
      match v.value with
      | .array _ => some (Value.array ys)
      | .vector _ cap => some (.vector ys cap)
      | _ => none).bind (assign s place) = _
    change view s place = some w at ok
    cases c <;> simpa [ok,leaf,pack,Value.elems,len,guard] using eq

theorem Repack.exposes (h : Repack flag x y u) : Exposes flag u y := by
  cases h with
  | direct => exact .direct
  | slice => exact .slice

theorem Repack.live (h : Repack flag x y u)
    (input : x.allowed .read = true) (reply : y.allowed .read = true) :
    u.allowed .read = true := by
  cases h with
  | direct => exact reply
  | @slice c xs ys len =>
    cases c with
    | none => exact reply
    | some n => simp [pack,Value.allowed,len] at *; exact ⟨input.1,reply⟩

theorem At.transferWidth (found : At p r x) (same : SameSize x u) : p.Width u := by
  induction found with
  | here => trivial
  | child _ _ ih => exact ih same
  | window _ _ =>
    obtain ⟨ys,rfl,len⟩ := same _ rfl
    exact ⟨_,rfl,by simp only [len,List.length_take,List.length_drop]; omega⟩

theorem Exposes.materialize (shown : Exposes flag x actual) (fits : SameSize actual y) :
    ∃ u, Repack flag x y u ∧ SameSize x u := by
  cases shown with
  | direct => exact ⟨_,.direct,fits⟩
  | @slice c xs =>
    obtain ⟨ys,rfl,size⟩ := fits _ rfl
    refine ⟨_,.slice size,?_⟩
    cases c with
    | none => exact fits
    | some => intro _ eq; contradiction

end Makoto.S1.Loans.Nested
