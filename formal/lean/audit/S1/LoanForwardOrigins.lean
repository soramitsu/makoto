import LoanForwardProgram
import LoanLengthsMeaning

/-! In addition to matching the root version and the projected fields,
require a selected congruence variable to name the preceding call and
its sole reference. Interpret it at the return value of that callee. -/
namespace Makoto.S1.Loans.Nested.Borrow.Forward
open Sequence Lengths Lengths.Calls
set_option autoImplicit false
set_option maxHeartbeats 7000000

def alias (site : Nat) := "cw" ++ toString site ++ "_0"

def route (prev : Option Nat) (raw : Source) : Bool :=
  match raw.via,prev with
  | [],_ => true
  | [j],some n => decide (raw.binders[j]? = some (alias n))
  | _,_ => false

def aligns : Option Nat → List Edit → Bool
  | _,[] => true
  | prev,e::rest => route prev e.ticket.raw && aligns none rest

def links (table : TableAt) : Option Nat → Block → Bool
  | prev,.done xs => (parseEdits table xs).any (aligns prev)
  | prev,.call xs n _ rest =>
      (parseEdits table xs).any (aligns prev) && links table (some n) rest

def audited (g : Sequence.Graph) (tickets : Oracle) :=
  (List.range g.entries.length).all fun i => links (tickets i) none ((g.env id).code i)

def Connected (prev : Option Nat) (posted : Option Value) (s : Frame) :=
  ∀ n, prev = some n → posted = s 0

def BoundAt (prev : Option Nat) (posted : Option Value) (raw : Source) (ρ : Valuation) :=
  raw.via = [] ∨ ∃ n j, prev = some n ∧ raw.via = [j] ∧
    raw.binders[j]? = some (alias n) ∧ ρ j = posted

def Authorized (ts : Table) (f : Proc) (σ : Scope) (prev : Option Nat)
    (posted : Option Value) (s : Frame) (e : Edit) :=
  ∃ l binder ρ, layout ts f.slots e.place = some l ∧ σ.binder e.place.root = some binder ∧
    e.ticket.check (e.op.label σ e.site) binder l e.op.limit = some () ∧
    BoundAt prev posted e.ticket.raw ρ ∧ Realized e.ticket s e.place l e.op.limit ρ

inductive Supported (ts : Table) (i : Nat) (f : Proc) :
    Scope → Option Nat → Option Value → Frame → List Edit → Frame → Scope → Prop
  | nil {σ prev posted s} : Supported ts i f σ prev posted s [] s σ
  | cons {σ prev posted s e u es t final} :
    Authorized ts f σ prev posted s e → Done i e s u →
    Supported ts i f (σ.bump e.place.root) none none u es t final →
    Supported ts i f σ prev posted s (e::es) t final

def LocalTrace (ts : Table) (i : Nat) (f : Proc) (table : TableAt)
    (σ : Scope) (prev : Option Nat) (posted : Option Value) (s : Frame)
    (xs : Regions.Core.Locals) (t : Frame) (final : Scope) :=
  Regions.Core.run i xs s = some t ∧
  ∃ es, parseEdits table xs = some es ∧ Supported ts i f σ prev posted s es t final

variable {ts : Table} {i : Nat} {f : Proc} {s t : Frame} {σ : Scope} {live : Domain}
  {es : List Edit} {seg : Segment} {xs : Regions.Core.Locals} {table : TableAt}
  {prev : Option Nat} {posted : Option Value} {a : Change} {e : Edit}

theorem authorized (good : e.pass ts f σ live = true) (extracted : change e = some a)
    (name : route prev e.ticket.raw = true) (connected : Connected prev posted s)
    (valid : Valid ts f.slots s) (domain : occupied s = live) :
    Authorized ts f σ prev posted s e := by
  subst live
  obtain ⟨shape,accepted⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨⟨⟩,admit⟩ := Option.isSome_iff_exists.mp accepted
  obtain ⟨l,path,rest⟩ := Option.bind_eq_some_iff.mp admit
  obtain ⟨binder,found,receipt⟩ := Option.bind_eq_some_iff.mp rest
  have present : occupied s e.place.root = true := by
    simp only [Edit.shape,Bool.and_eq_true] at shape
    exact shape.1.1.1
  obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp extracted
  simp only [guard] at guarded
  split at guarded <;> try contradiction
  rename_i zero
  unfold route at name
  split at name
  · rename_i simpler
    exact ⟨_,_,_,path,found,receipt,.inl simpler,
      localRealized receipt path valid present simpler⟩
  · rename_i j n via
    let ρ := fun k => if k = j then posted else direct e.ticket s e.place k
    refine ⟨_,_,ρ,path,found,receipt,.inr ⟨n,j,rfl,via,of_decide_eq_true name,by simp [ρ]⟩,?_⟩
    apply realize receipt path valid present
    intro k mem
    simp only [via,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> simp [ρ,direct,connected n rfl,zero]
  · contradiction

theorem supported (ok : region ts f σ live es = some seg) (linked : aligns prev es = true)
    (typed : Valid ts f.slots s) (domain : occupied s = live)
    (connected : Connected prev posted s) (i : Nat) :
    ∃ t, scan ts f.slots f.formals (instructions es) s = some t ∧
      Supported ts i f σ prev posted s es t seg.scope := by
  induction es generalizing σ live s seg prev posted with
  | nil => cases ok; exact ⟨_,rfl,.nil⟩
  | cons e rest ih =>
    rw [region] at ok
    obtain ⟨_,pass,read⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,auth,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,accept,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    simp only [guard] at pass
    split at pass <;> try contradiction
    rename_i yes
    obtain ⟨current,further⟩ := Bool.and_eq_true_iff.mp linked
    obtain ⟨mid,first,second,v,occ,done⟩ := performed yes typed domain i
    obtain ⟨t,ran,history⟩ :=
      ih (posted := none) accept further v occ (fun _ absurd => by contradiction)
    refine ⟨t,?_,.cons (authorized yes auth current connected typed domain) done history⟩
    simp only [instructions,scan,first,second,Option.bind,ran]

theorem localized (ok : localPart ts f table σ live xs = some seg)
    (linked : (parseEdits table xs).any (aligns prev) = true)
    (typed : Valid ts f.slots s) (domain : occupied s = live)
    (connected : Connected prev posted s) (ran : Regions.Core.run i xs s = some t) :
    Valid ts f.slots t ∧ Returns f.formals s t ∧ occupied t = seg.live ∧
      t 0 = effect seg.actions (s 0) ∧ LocalTrace ts i f table σ prev posted s xs t seg.scope := by
  obtain ⟨es,parsed,accept⟩ := Option.bind_eq_some_iff.mp ok
  rw [parsed] at linked
  cases exactEdits parsed
  obtain ⟨u,actual,history⟩ := supported accept linked typed domain connected i
  obtain ⟨v,seen,live',post⟩ := regionRun accept typed domain
  cases Option.some.inj (actual.symm.trans seen)
  obtain ⟨walk,valid,keep⟩ := scanned typed actual i
  cases Option.some.inj (ran.symm.trans walk)
  exact ⟨valid,keep.returns,live',post,ran,_,parsed,history⟩

end Makoto.S1.Loans.Nested.Borrow.Forward
