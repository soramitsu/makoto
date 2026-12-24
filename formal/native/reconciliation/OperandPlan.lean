import OperandClosure

/-!
Close each ordered row without an external position. An entry can be
instantiated only after its guard, validity, or normal-return requirement
is established. The shared environment installs the decoder's specific
read histories before evaluating any entry.
-/
namespace NiuePay.OperandPlan
open ExecutionOperands ExecutionWrites ExecutionHelpers OperandClosure
set_option autoImplicit false

def ordinary : Slot → Bool
  | .other => false
  | _ => true

inductive Formula where
  | base (slot : Slot) (closed : ordinary slot)
  | scalar (shape : Scalar.Shape)
  | writes (t : Trace)
  | helper (r : Rule)
  | dimension (e : Int) (a : ExecutionDimensions.Arm)
      (size : e ∈ ExecutionDimensions.sizes) (ok : a.valid e)

def ready (x : Context) : Formula → Prop
  | .base .. | .dimension .. => True
  | .scalar shape => Scalar.passes (inputs x false) shape.guard = some true
  | .writes t => (!t.gated || x.frame.passed) = true
  | .helper r => valid x.tables r ∧ normal (run false x.tables x.state emittedChoice r)

def bind (x : Context) : (f : Formula) → ready x f → Entry x
  | .base a h, _ => .base a (by intro e; subst a; contradiction)
  | .scalar shape, h => .scalar shape h
  | .writes t, h => .writes t h
  | .helper r, h => .helper r h.1 h.2
  | .dimension e a size ok, _ => .dimension e a size ok

structure ReadSite where
  name : String
  last : Nat
  t : Trace
  visible : t.events.length ≤ last+1

def ReadSite.fits (site : ReadSite) (name : String) (n : Nat) : Bool :=
  site.name == name && site.last == n

def usable (x : Context) (sites : List ReadSite) : Prop :=
  ∀ p ∈ sites, (!p.t.gated || x.frame.passed) = true

def resolve (x : Context) (sites : List ReadSite) (ok : usable x sites)
    (name : String) (n : Nat) : Option (Local x.frame n) :=
  match h : sites.find? (fun p => p.fits name n) with
  | none => none
  | some p => some ⟨p.t,ok p (List.mem_of_find?_eq_some h),by
      have m := List.find?_some h
      simp [ReadSite.fits] at m
      exact m.2 ▸ p.visible⟩

def install (x : Context) (sites : List ReadSite) (ok : usable x sites) : Context :=
  { x with locals := resolve x sites ok }

theorem observed (x : Context) (sites : List ReadSite) (ok : usable x sites)
    (p : ReadSite) (atSite : sites.find? (fun q => q.fits p.name p.last) = some p) :
    ∃ j v, j < p.t.events.length ∧ ∀ c,
      observe x.frame c p.t = some (j,v) ∧
      ((inputs (install x sites ok) c).active p.name p.last).val = j := by
  let localRead : Local x.frame p.last :=
    ⟨p.t,ok p (List.mem_of_find?_eq_some atSite),p.visible⟩
  have r : resolve x sites ok p.name p.last = some localRead := by
    unfold resolve
    split
    · rename_i he
      rw [atSite] at he
      contradiction
    · rename_i q he
      rw [atSite] at he
      cases he
      rfl
  simp only [inputs,install,r]
  exact read_local localRead

def entries (x : Context) (fs : List Formula) (ok : ∀ f ∈ fs, ready x f) :=
  fs.attach.map fun f => bind x f.val (ok _ f.property)

theorem complete_row (x : Context) (sites : List ReadSite) (ok : usable x sites)
    (fs : List Formula) (atCall : ∀ f ∈ fs, ready (install x sites ok) f) :
    ∃ vs, vs.length = fs.length ∧ ∀ c,
      call c (entries (install x sites ok) fs atCall) = some vs := by
  obtain ⟨vs,h,agree⟩ := ordered_call (entries (install x sites ok) fs atCall)
  exact ⟨vs,by simpa [entries] using h,agree⟩

#print axioms observed
#print axioms complete_row
end NiuePay.OperandPlan
