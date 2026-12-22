import AggregateDirect
import AggregateRows

/-! Positive length facts and aliases come from the same generated
    binder environment as the declaration. The selected chain must
    establish the comparison before the constant matrix can succeed.
    The native receipt checker also checks the original, canonical bytes. -/
namespace Makoto.S1.Aggregate
open NativeProof CoreJson EvidenceReplay Loans.Nested.Borrow Sequence.Certificates
set_option autoImplicit false
set_option maxHeartbeats 5000000

def ref (i : Nat) (path : List String) :=
  path.foldl (fun (x : J) n => .arr [.str "proj",x,.str n]) (.arr [.str "var",.nat i])

def len (i : Nat) (path : List String) : J :=
  .arr [.str "app",.str "Makoto.Seq.len",.arr [ref i path]]

def num (i : Nat) : J := .arr [.str "int",.str (toString i)]

def Obligation.projection (a : Obligation) : Lengths.Source where
  binders := a.ctx.vars.map Prod.fst
  hyps := (a.ctx.facts.map fun (root,names,k) => J.arr [.str "eq",len root names,num k]) ++
    (a.ctx.aliases.map fun (left,right) => J.arr [.str "eq",ref left [],ref right []])
  claim := .arr [.str "lt",num a.index,len a.root a.path]
  root := a.root
  via := a.via

def Obligation.layout (a : Obligation) : Lengths.Layout := ⟨a.path,a.width⟩
def Obligation.limit (a : Obligation) : Lengths.Cap := ⟨a.index,true⟩
def Obligation.selector (a : Obligation) : EvidenceSource.Selector :=
  if !a.prior.isEmpty then .direct else if a.via.isEmpty then .bounds else .congruence

abbrev Payload := Bytes × Bytes

def ticket (base : Bytes) (a : Obligation) (r : Payload) : Lengths.Ticket :=
  ⟨a.projection,⟨EvidenceSource.profile4,base,a.label,r.1⟩,r.2⟩

def leaf (a : Obligation) (t : Lengths.Ticket) : Leaf :=
  let ok := decide (a.label = t.expected.id) && t.raw.valid a.binder a.layout a.limit
  if a.prior.isEmpty then collapsed a.selector 0 ok
  else ⟨.direct,ok,Direct.width a.prior,[Direct.matrix a.prior a.index]⟩

def checkTicket (a : Obligation) (t : Lengths.Ticket) :=
  replay (leaf a t) t.expected t.file

def grant (base : Bytes) (a : Obligation) (r : Payload) :=
  checkTicket a (ticket base a r)

theorem selected {a : Obligation} {t : Lengths.Ticket}
    (ok : checkTicket a t = some ()) : Lengths.Selected t a.label a.binder a.layout a.limit := by
  have ready := side ok
  have needed : (decide (a.label = t.expected.id) &&
      t.raw.valid a.binder a.layout a.limit) = true := by
    unfold leaf at ready
    split at ready <;> exact ready
  simp only [Lengths.Source.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at needed
  rcases needed with ⟨named,⟨⟨bound,unique,claim,fit⟩,declared⟩,facts⟩
  refine ⟨named,bound,unique,claim,fit,declared,?_,?_⟩
  · intro fact seen
    obtain ⟨j,member,origin⟩ := List.mem_flatMap.mp (facts fact seen)
    exact ⟨j,member,Lengths.present origin⟩
  · intro sizes holds
    rw [Lengths.identified holds]
    exact fit

def Replayed (base : Bytes) (a : Obligation) (r : Payload) :=
  let t := ticket base a r
  let l := leaf a t
  a.index < a.width ∧
  Lengths.Selected t a.label a.binder a.layout a.limit ∧
  (a.prior ≠ [] → ∀ xs, Direct.Consistent a.prior xs → a.index < Direct.get xs (Direct.width a.prior)) ∧
  ∃ c, EvidenceRead.read r.2 = some c ∧ c.toExpected = t.expected ∧
    r.2 = EvidenceWire.render c ∧ c.translation = a.selector ∧
    c.profile = EvidenceSource.profile4 ∧ c.prepared = false ∧
    MixedReceipt.check kernel 2048 l.width l.rows c.weights = true

theorem replayed {base : Bytes} {a : Obligation} {r : Payload}
    (ok : grant base a r = some ()) : Replayed base a r := by
  unfold grant at ok
  have valid := selected ok
  unfold checkTicket at ok
  obtain ⟨c,read,expected,canonical,route,profile,prep,_,ran⟩ := contents ok
  refine ⟨valid.fits,valid,?_,c,read,expected,canonical,?_,profile,prep,ran⟩
  · intro nonempty
    apply Direct.establishes
    intro xs width
    rw [leaf,if_neg (by simpa using nonempty : ¬ a.prior.isEmpty = true)] at ok
    exact refutes ok xs width
  · unfold leaf at route
    split at route
    · exact route
    · rename_i no
      simpa [Obligation.selector,no] using route

def series (base : Bytes) : List Obligation → List Payload → Bool
  | [],[] => true
  | a::as,r::rs => (grant base a r).isSome && series base as rs
  | _,_ => false

def Every (base : Bytes) (as : List Obligation) (rs : List Payload) :=
  as.length = rs.length ∧
    ∀ (i : Nat) a, as[i]? = some a → ∃ r, rs[i]? = some r ∧ Replayed base a r

theorem every {base : Bytes} {as : List Obligation} {rs : List Payload}
    (ok : series base as rs = true) : Every base as rs := by
  induction as generalizing rs with
  | nil => cases rs <;> first | contradiction | exact ⟨rfl,by simp⟩
  | cons a as ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨pass,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨len,all⟩ := ih rest
      refine ⟨by simp [len],?_⟩
      intro i b eq
      cases i with
      | zero =>
        cases eq
        obtain ⟨⟨⟩,grant⟩ := Option.isSome_iff_exists.mp pass
        exact ⟨r,rfl,replayed grant⟩
      | succ n => exact all n b eq

#print axioms replayed
#print axioms every
end Makoto.S1.Aggregate
