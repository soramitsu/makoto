/-! Ordered calls, field effects, descriptor publication and exceptions
in AArch64_TranslateAddress. The address walk, debug result and granule
protection result remain explicit inputs. The granule implementation
choice for DC is true in both qualified Arm configurations. -/
namespace NiuePay.AddressFlow
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

inductive Event where
  | counterStart | regime | info | start | walk | debug | trap
  | protect | status | physical | counterStop | virtual | finish | publish
  deriving DecidableEq, Repr

abbrev Trace := List Event
abbrev Table := Array Trace

/-- Access class 0 is instruction fetch, 1 is SPE, 2 is data cache,
3 is any other access. Debug returns 0 normally, 1 with a recorded fault,
or 2 with an exception. The counter may change during translation. -/
structure Query where
  access : Fin 4
  before : Bool
  after : Bool
  rme : Bool
  fault : Bool
  debug : Fin 3
  denied : Bool

def index (q : Query) : Nat :=
  (((((q.access.val*2+q.before.toNat)*2+q.after.toNat)*2+q.rme.toNat)*2+q.fault.toNat)*3+
    q.debug.val)*2+q.denied.toNat

def specification (newer : Bool) (q : Query) : Trace := Id.run do
  let measured := decide (q.access.val ≥ 2)
  let mut es : Trace := []
  if measured && q.before then es := [.counterStart]
  if newer then es := es ++ [.regime,.info,.start]
  es := es ++ [.walk]
  let mut fault := q.fault
  if !fault && q.access.val != 0 then
    es := es ++ [.debug]
    if q.debug.val == 2 then return es ++ [.trap]
    fault := q.debug.val == 1
  if q.rme && !fault then
    es := es ++ [.protect]
    if q.denied then
      es := es ++ [.status,.physical]
      fault := true
  if !fault && q.access.val == 0 then
    es := es ++ [.debug]
    if q.debug.val == 2 then return es ++ [.trap]
  if measured && q.after then es := es ++ [.counterStop]
  es := es ++ [.virtual]
  if newer then es := es ++ [.finish]
  return es ++ [.publish]

def Covers (tbl : Table) (newer : Bool) : Prop :=
  tbl.size = 384 ∧ ∀ (a : Fin 4) (b c d e : Bool) (f : Fin 3) (g : Bool),
    let q : Query := ⟨a,b,c,d,e,f,g⟩
    tbl[index q]? = some (specification newer q)

instance (tbl : Table) (now : Bool) : Decidable (Covers tbl now) := by
  unfold Covers
  infer_instance

theorem complete {t : Table} {v : Bool} (ok : Covers t v) (q : Query) :
    t[index q]? = some (specification v q) := ok.2 _ _ _ _ _ _ _

def added : Event → Bool
  | .regime | .info | .start | .finish => true
  | _ => false

def reduce (es : Trace) := es.filter fun e => !added e

theorem erase (q : Query) : reduce (specification true q) = specification false q := by
  have h : ∀ (a : Fin 4) (b c d e : Bool) (f : Fin 3) (g : Bool),
      let i : Query := ⟨a,b,c,d,e,f,g⟩
      reduce (specification true i) = specification false i := by decide +kernel
  exact h _ _ _ _ _ _ _

def Exits (es : Trace) : Prop :=
  (es.getLast? = some .trap ∧ .finish ∉ es ∧ .publish ∉ es ∧ .virtual ∉ es) ∨
  (es.getLast? = some .publish ∧ .trap ∉ es ∧
    (es.reverse.take 3) = [.publish,.finish,.virtual])

instance (es : Trace) : Decidable (Exits es) := by unfold Exits; infer_instance

theorem exit {t : Table} (ok : Covers t true) (q : Query) :
    ∃ es, t[index q]? = some es ∧ Exits es := by
  have h : ∀ (a : Fin 4) (b c d e : Bool) (f : Fin 3) (g : Bool),
      Exits (specification true ⟨a,b,c,d,e,f,g⟩) := by decide +kernel
  exact ⟨_,complete ok q,h _ _ _ _ _ _ _⟩

variable {α : Type}

/-- Model each *observed* operation as a possibly failing state transformer.
There is no presumption of purity of context computation across revisions. -/
def play (f : α → Event → Option α) (s : α) (t : Table) (q : Query) : Option α := do
  let es ← t[index q]?
  es.foldlM f s

theorem corresponding {l r : Table} {v : Bool} (p : Covers l v) (h : Covers r v)
    (f : α → Event → Option α) (s : α) (q : Query) :
    play f s l q = play f s r q := by
  simp only [play,complete p,complete h]

theorem stable {old new : Table} (p : Covers old false) (h : Covers new true)
    (f : α → Event → Option α)
    (idle : ∀ e, added e = true → ∀ x, f x e = some x) (s : α) (q : Query) :
    play f s new q = play f s old q := by
  have drop (es : Trace) (x : α) : es.foldlM f x = (reduce es).foldlM f x := by
    induction es generalizing x with
    | nil => rfl
    | cons e es ih =>
      cases hit : added e with
      | true =>
        simp only [reduce,List.filter_cons,hit,Bool.not_true,Bool.false_eq_true,if_false,
          List.foldlM_cons,idle e hit,Option.bind_eq_bind,Option.bind_some]
        exact ih x
      | false =>
        simp only [reduce,List.filter_cons,hit,Bool.not_false,if_true,List.foldlM_cons]
        exact congrArg (fun k => (f x e).bind k) (funext (ih ·))
  simp only [play,complete p,complete h,Option.bind_eq_bind,Option.bind_some]
  rw [drop (specification true q),erase]

#print axioms complete
#print axioms erase
#print axioms exit
#print axioms corresponding
#print axioms stable
end NiuePay.AddressFlow
