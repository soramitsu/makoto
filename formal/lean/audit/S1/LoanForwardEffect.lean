import LoanSummarySound

/-! An ordered write effect is a list of paths, element numbers and
octets. It does not mention a stack, local indices or procedure IDs. -/
namespace Makoto.S1.Loans.Nested.Borrow.Forward
open Lengths
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure Change where
  fields : List Nat
  position : Nat
  value : UInt8
  deriving DecidableEq

abbrev Script := List Change

def replaceAt (k : Nat) (x : UInt8) : List Nat → Value → Option Value
  | [],.array cells => do
    let _ ← cells[k]?
    return .array (cells.set k (octet x))
  | [],.vector cells cap => do
    let _ ← cells[k]?
    return .vector (cells.set k (octet x)) cap
  | i::rest,.record tag items => do
    let y ← replaceAt k x rest (← items[i]?)
    return .record tag (items.set i y)
  | _,_ => none

def Change.apply (a : Change) := replaceAt a.position a.value a.fields

def effect : Script → Option Value → Option Value
  | [],v => v
  | a::rest,v => effect rest (v.bind a.apply)

theorem compose (a b : Script) (v : Option Value) :
    effect (a ++ b) v = effect b (effect a v) := by
  induction a generalizing v with
  | nil => rfl
  | cons _ _ ih => exact ih _

def path : List Proj → Option (List Nat)
  | [] => some []
  | .field i::ps => return i :: (← path ps)
  | _ => none

theorem parsedPath {ps : List Proj} {ns : List Nat} (found : path ps = some ns) :
    ps = ns.map Proj.field := by
  induction ps generalizing ns with
  | nil => cases found; rfl
  | cons p ps ih =>
    cases p <;> try contradiction
    obtain ⟨xs,ok,eq⟩ := Option.bind_eq_some_iff.mp found
    cases eq
    rw [ih ok]
    rfl

def change (e : Edit) : Option Change := do
  guard (e.place.root = 0)
  return ⟨← path e.place.path,e.position,e.value⟩

variable {s t : Frame} {slot k : Nat} {x : UInt8} {e : Edit} {a : Change}
  {ts : Table} {f : Proc} {σ : Scope} {live : Domain}

theorem descended (index : S1.index s slot = some k)
    (ns : List Nat) (v : View) :
    (descend s v (ns.map Proj.field ++ [.index slot])).bind
      (fun w => w.replace (octet x)) =
      (replaceAt k x ns v.value).bind v.replace := by
  induction ns generalizing v with
  | nil =>
    obtain ⟨value,put⟩ := v
    cases value <;> simp only [List.map_nil,List.nil_append,descend,index,bind,Option.bind,
      replaceAt,View.child,pure]
    all_goals
      cases ‹List Value›[k]? <;> rfl
  | cons i rest ih =>
    obtain ⟨value,put⟩ := v
    cases value <;> simp only [List.map_cons,List.cons_append,descend,replaceAt,bind,Option.bind]
    rename_i tag items
    cases atI : items[i]? with
    | none => rfl
    | some z =>
      have step := ih ((View.mk (.record tag items) put).child z
        (fun y => .record tag (items.set i y)))
      simp only [View.child,Option.bind] at step
      simp only [step,View.child]
      cases replaceAt k x rest z <;> rfl

theorem assigned {ns : List Nat} (index : S1.index s slot = some k)
    (put : assign s ⟨0,ns.map Proj.field ++ [.index slot]⟩ (octet x) = some t) :
    t 0 = (s 0).bind (replaceAt k x ns) := by
  have nonempty : (ns.map Proj.field ++ [Proj.index slot]).isEmpty = false := by simp
  simp only [assign,nonempty,Bool.false_eq_true,if_false,view,bind,Option.bind] at put
  cases present : s 0 with
  | none => rw [present] at put; contradiction
  | some root =>
    rw [present] at put
    change ((descend s ⟨root,some⟩ (ns.map Proj.field ++ [.index slot])).bind
      fun v => (v.replace (octet x)).bind fun w => some (setSlot s 0 (some w))) = some t at put
    rw [←Option.bind_assoc,descended index] at put
    cases changed : replaceAt k x ns root with
    | none => rw [changed] at put; contradiction
    | some v =>
      rw [changed] at put
      cases put
      exact changed.symm

theorem next (good : e.pass ts f σ live = true)
    (authorized : change e = some a)
    (valid : Valid ts f.slots s) (domain : occupied s = live) :
    ∃ t, advance ts f.slots f.formals s e.check = some (e.op.stage s) ∧
      advance ts f.slots f.formals (e.op.stage s) e.store = some t ∧
      Valid ts f.slots t ∧ occupied t = extend live e ∧ t 0 = (s 0).bind a.apply := by
  obtain ⟨t,first,second,typed,post,_⟩ := performed good valid domain 0
  refine ⟨t,first,second,typed,post,?_⟩
  have mid := (step valid first ⟨0,e.site⟩).2.1
  obtain ⟨⟨value,read,wrote⟩,_⟩ := placed mid second
  have ok := fitsByte e.value
  change operand _ (.const (octet e.value)) = some _ at read
  simp [operand,octet,Value.num,Value.literal,ok] at read
  subst value
  obtain ⟨_,allow,rest⟩ := Option.bind_eq_some_iff.mp authorized
  obtain ⟨fields,found,result⟩ := Option.bind_eq_some_iff.mp rest
  cases result
  simp only [guard] at allow
  split at allow <;> try contradiction
  rename_i zero
  obtain ⟨shape,_⟩ := Bool.and_eq_true_iff.mp good
  simp only [Edit.shape,Edit.op,Op.space,vacant,Bool.and_eq_true,decide_eq_true_eq] at shape
  obtain ⟨⟨⟨present,⟨⟨empty,_⟩,_⟩,fit⟩,_⟩,_⟩ := shape
  have ne : e.slot ≠ 0 := by
    intro eq
    rw [zero,←eq] at present
    simp [present] at empty
  have number : S1.index (e.op.stage s) e.slot = some e.position := by
    simp [Edit.op,Op.stage,S1.index,natValue,Value.num,setSlot,fit,guard]
  change assign _ (indexed e.place e.slot) _ = some t at wrote
  simp only [indexed,zero,parsedPath found] at wrote
  have exactChange := assigned number wrote
  rw [show e.op.stage s 0 = s 0 from slot_frame _ _ ne.symm] at exactChange
  exact exactChange

end Makoto.S1.Loans.Nested.Borrow.Forward
