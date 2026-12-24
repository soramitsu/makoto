import InnerObserve

/-! Scope a helper by decoder, local event position and argument
values. The read-only projection must stay stable on successful
continuations. A failed helper has no such obligation. -/
namespace NiuePay.InnerRequests
open InnerPaths ExecutionWrites
set_option autoImplicit false

structure Site where
  decoder : String
  name : String
  ordinal : Nat
  arguments : List Expr

structure Request where
  decoder : String
  name : String
  ordinal : Nat
  arguments : List Int

variable {σ : Type}

def request (m : Machine σ) (s : Store σ) (site : Site) (c : Bool) : Request :=
  ⟨site.decoder,site.name,site.ordinal,site.arguments.map (eval (frame m s) c)⟩

theorem equal (m : Machine σ) (s : Store σ) (site : Site) :
    request m s site true = request m s site false := by
  have h : eval (frame m s) true = eval (frame m s) false := funext (expression _)
  simp [request,h]

def find (table : List Site) (decoder k : String) (i : Nat) :=
  table.find? (fun x => x.decoder == decoder && x.name == k && x.ordinal == i)

structure Handlers (σ : Type) where
  sail : Request → Store σ → Response σ
  emitted : Request → Store σ → Pending σ

def Agrees (h : Handlers σ) : Prop :=
  ∀ req s, req.name ≠ "CheckMOPSEnabled" → h.emitted req s = encode (h.sail req s)

def scope (m : Machine σ) (table : List Site) (decoder : String) (h : Handlers σ) : Machine σ :=
  {m with
    sail := fun k i s =>
      match find table decoder k i with
      | none => .thrown s (.failed "missing helper")
      | some site => h.sail (request m s site false) s
    emitted := fun k i s =>
      match find table decoder k i with
      | none => ⟨s,some (.failed "missing helper")⟩
      | some site => h.emitted (request m s site true) s}

theorem handler_eq (m : Machine σ) (table : List Site) (decoder : String)
    (h : Handlers σ) (ok : Agrees h) : InnerObserve.Others (scope m table decoder h) := by
  intro name ne i s
  unfold scope
  simp only
  cases hit : find table decoder name i with
  | none => rfl
  | some site =>
    have flag := List.find?_some hit
    simp only [Bool.and_eq_true,beq_iff_eq] at flag
    simp only [equal]
    exact ok _ s (by change site.name ≠ _; rwa [flag.1.2])

def snapshot (m : Machine σ) (start : Store σ) : Machine σ :=
  {m with read := fun _ => m.read start}

/-- Sufficient even if a predicate occurs on both sides of a helper.
    Only successful actions occurring in the actual list are constrained. -/
def Stable (m : Machine σ) (es : List Event) : Prop :=
  ∀ e ∈ es, ∀ s t, sourceAction m s e.action = .ok t → m.read t = m.read s

theorem cached (m : Machine σ) (start : Store σ) (es : List Event)
    (ok : Stable m es) (s : Store σ) (initial : m.read s = m.read start) :
    source (snapshot m start) es s = source m es s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have rest : Stable m es := fun a member => ok a (by simp [member])
    have test : ∀ q, holds (snapshot m start) s false q = holds m s false q := by
      intro q
      simp [holds,frame,snapshot,initial]
    have action : sourceAction (snapshot m start) s e.action = sourceAction m s e.action := by
      cases e.action <;> simp [sourceAction,test] <;> rfl
    simp only [source, test, action]
    split
    · cases outcome : sourceAction m s e.action with
      | thrown => rfl
      | ok t => exact ih rest t ((ok e (by simp) s t outcome).trans initial)
    · exact ih rest s initial

theorem simulation (m : Machine σ) (es : List Event) (start : Store σ)
    (ok : Stable m es) (contract : Implements m) :
    generated m es ⟨start,none⟩ = encode (source (snapshot m start) es start) := by
  rw [cached m start es ok start rfl, early_paths m contract]

#print axioms equal
#print axioms handler_eq
#print axioms cached
#print axioms simulation
end NiuePay.InnerRequests
