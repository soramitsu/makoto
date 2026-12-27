import HostFlowGoals

/-! Small checked rules for a fixed-width host result. Each rule names
    its necessary hypotheses and its conclusion. Admission compares
    actual term trees. No assertion about the observation symbol is
    needed to prove the length, status or frame properties here. -/
namespace Makoto.S1.HostLive.StaticFlow.WindowRows
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

structure Layout where
  old : Term
  current : Term
  written : Term
  status : Term
  bytes : Term
  result : Term
  width : Nat

structure Rule where
  premises : List Term
  conclusion : Term

def Valid (r : Rule) :=
  ∀ (p : Schema.Program) [Meaning] (ρ : Valuation),
    (∀ h ∈ r.premises, h.holds p ρ) → r.conclusion.holds p ρ

def Layout.endAt (x : Layout) : Term := .int x.width
def sameSize (x : Layout) : Term := .bin .eq (.len x.current) (.len x.old)
def short (x : Layout) (t : Term) : Term := .bin .and
  (.bin .lt (.int 0) (.len t)) (.bin .lt (.len t) x.endAt)

def inside (x : Layout) : Term := .bin .and (.bin .le (.int 0) (.int 0))
  (.bin .and (.bin .le (.int 0) x.endAt) (.bin .le x.endAt (.len x.old)))

def wrong (x : Layout) : Term := .bin .imp (.not (inside x))
  (.bin .and (.bin .eq x.current x.old) (.bin .lt x.status (.int 0)))

def atByte (t i : Term) : Term := .get (.Int .U8) t i

def bound (x : Layout) (first prior : Bool) : Rule :=
  let i := if first then Term.int 0 else x.endAt
  let t := if prior then x.old else x.current
  ⟨[sameSize x,if first then short x x.current else .bin .gt (.len x.current) x.endAt],
    .bin .and (.bin .le (.int 0) i) (.bin .lt i (.len t))⟩

def status (x : Layout) : Rule :=
  ⟨[.bin .or (.bin .and (.bin .le (.int (-4095)) x.status) (.bin .le x.status (.int (-1))))
     (.bin .eq x.status x.endAt),.bin .eq x.result x.status],
    .bin .or (.bin .and (.bin .le (.int (-4095)) x.result) (.bin .lt x.result (.int 0)))
      (.bin .eq x.result x.endAt)⟩

def negative (x : Layout) : Rule :=
  ⟨[sameSize x,wrong x,.bin .eq x.bytes x.current,.bin .eq x.result x.status],
    .bin .imp (.bin .lt (.len x.bytes) x.endAt) (.bin .lt x.result (.int 0))⟩

def firstByte (x : Layout) : Rule :=
  ⟨[sameSize x,wrong x,.bin .eq x.bytes x.current],
    .bin .imp (short x x.bytes)
      (.bin .eq (atByte x.bytes (.int 0)) (atByte x.old (.int 0)))⟩

def tailByte (x : Layout) : Rule :=
  ⟨[sameSize x,.bin .eq x.bytes x.current,
     .bin .imp (inside x) (.bin .eq (.len x.written) (.bin .sub x.endAt (.int 0))),
     .bin .imp (inside x) (.bin .eq x.current (.splice x.old (.int 0) x.endAt x.written))],
    .bin .imp (.bin .gt (.len x.bytes) x.endAt)
      (.bin .eq (atByte x.bytes x.endAt) (atByte x.old x.endAt))⟩

private theorem pair {p : Schema.Program} [Meaning] {ρ : Valuation} {h : Term} {hs : List Term}
    (all : ∀ t ∈ h::hs, t.holds p ρ) : h.holds p ρ ∧ ∀ t ∈ hs, t.holds p ρ :=
  ⟨all h (by simp),fun t mem => all t (.tail _ mem)⟩

private theorem intEq {x y : Int} : Image.int x = Image.int y ↔ x = y := by simp [Image.int]

theorem bounds (x : Layout) (first prior : Bool) : Valid (bound x first prior) := by
  intro p m ρ all
  obtain ⟨same,rest⟩ := pair all
  have guard := (pair rest).1
  cases first <;> cases prior <;>
    simp only [bound,short,sameSize,Layout.endAt,Bool.false_eq_true,if_false,if_true,
      Term.holdsEq,Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.holdsGt,Term.valLen,
      Term.valInt,Image.numInt,intEq] at same guard ⊢ <;> omega

theorem statusValid (x : Layout) : Valid (status x) := by
  intro p m ρ all
  obtain ⟨range,rest⟩ := pair all
  have eq := (pair rest).1
  simp only [status,Term.holdsAnd,Term.holdsOr,Term.holdsLe,Term.holdsLt,
    Term.holdsEq,Term.valInt,Image.numInt] at range eq ⊢
  rw [eq]
  exact range.imp_left fun ⟨lo,hi⟩ => ⟨lo,by omega⟩

private theorem facts {p : Schema.Program} [Meaning] {ρ : Valuation} {x : Layout}
    (same : (sameSize x).holds p ρ) (bad : (wrong x).holds p ρ)
    (eq : (Term.bin .eq x.bytes x.current).holds p ρ)
    (small : (x.bytes.val p ρ).children.length < x.width) :
    x.bytes.val p ρ = x.old.val p ρ ∧ (x.status.val p ρ).num < 0 := by
  simp only [sameSize,wrong,inside,Layout.endAt,Term.holdsEq,Term.holdsImp,
    Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.holdsNot,Term.valLen,Term.valInt,
    Image.numInt,intEq] at same bad eq
  rw [eq] at small ⊢
  exact bad (by omega)

theorem negativeValid (x : Layout) : Valid (negative x) := by
  intro p m ρ all
  obtain ⟨same,rest⟩ := pair all
  obtain ⟨bad,rest⟩ := pair rest
  obtain ⟨eq,rest⟩ := pair rest
  have final := (pair rest).1
  simp only [negative,Layout.endAt,Term.holdsImp,Term.holdsLt,Term.holdsEq,
    Term.valLen,Term.valInt,Image.numInt] at final ⊢
  intro low
  rw [final]
  exact (facts same bad eq (by omega)).2

theorem firstValid (x : Layout) : Valid (firstByte x) := by
  intro p m ρ all
  obtain ⟨same,rest⟩ := pair all
  obtain ⟨bad,rest⟩ := pair rest
  have eq := (pair rest).1
  simp only [firstByte,short,Layout.endAt,Term.holdsImp,Term.holdsAnd,Term.holdsLt,
    Term.holdsEq,Term.valLen,Term.valInt,Image.numInt,atByte,Term.valGet]
  intro guard
  rw [(facts same bad eq (by omega)).1]

private theorem spliceEnd (d : Image) (xs ys : List Image) (n : Nat) (width : ys.length = n) :
    nth d (ys ++ xs.drop n) n = nth d xs n := by
  simp [nth,List.getElem?_append_right (show ys.length ≤ n by omega),width]

theorem tailValid (x : Layout) : Valid (tailByte x) := by
  intro p m ρ all
  obtain ⟨same,rest⟩ := pair all
  obtain ⟨eq,rest⟩ := pair rest
  obtain ⟨size,rest⟩ := pair rest
  have replace := (pair rest).1
  simp only [tailByte,sameSize,inside,Layout.endAt,atByte,Term.holdsEq,Term.holdsImp,
    Term.holdsAnd,Term.holdsLe,Term.holdsGt,Term.valLen,Term.valInt,Term.valBin,
    Term.valGet,Term.valSplice,Image.numInt,intEq,numeric] at same eq size replace ⊢
  rw [eq]
  intro long
  have full := size (by omega)
  rw [replace (by omega),Image.childrenNode]
  simp only [Int.toNat_zero,Int.toNat_natCast,List.take_zero,List.nil_append]
  exact spliceEnd _ _ _ _ (by omega)

def rules (x : Layout) : List Rule :=
  [bound x true false,bound x true true,bound x false false,bound x false true,
    status x,negative x,firstByte x,tailByte x]

theorem justified {x : Layout} {r : Rule} (member : r ∈ rules x) : Valid r := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact bounds _ _ _ | exact statusValid _ | exact negativeValid _ |
    exact firstValid _ | exact tailValid _

def applies (g : Obligation) (r : Rule) : Bool :=
  decide (r.conclusion = g.claim) && r.premises.all fun h => decide (h ∈ g.hyps)

def accepts (x : Layout) (g : Obligation) : Bool := (rules x).any (applies g)

theorem valid {p : Schema.Program} [Meaning] {g : Obligation} {x : Layout}
    (ok : accepts x g = true) : g.Valid p := by
  obtain ⟨r,member,yes⟩ := List.any_eq_true.mp ok
  simp only [applies,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at yes
  intro ρ _ hyps
  rw [← yes.1]
  exact justified member p ρ (fun h mem => hyps h (yes.2 h mem))

def bytes (n : Nat) : Term := .var (.free n HostQuestions.byteSlice)
def signed (n : Nat) : Term := .var (.free n (.Int .I64))
def prefixLayout : Layout := ⟨bytes 3,bytes 5,bytes 6,signed 4,bytes 7,signed 8,96⟩

def verify (p : Schema.Program) (i : Nat) (x : Layout) :=
  (Wrapper.questions p i).any fun gs => gs.all (accepts x)

theorem certified {bs : List UInt8} {p : Schema.Program} {i : Nat} {x : Layout}
    (read : decodeAll bs = some p) (yes : verify p i x = true) :
    (∀ q, Represents bs q ↔ q = p) ∧
    (∃ f rows, p.fns[i]? = some f ∧ HostQuestions.goals p f = some rows ∧
      ∀ [m : Meaning], @Wrapper.AllGoals m p rows) ∧
    ∀ (base : Meaning) obs, @Wrapper.Correct (HostQuestions.Fixed.extend p obs base) p i obs := by
  obtain ⟨rows,gen,accepted⟩ := (Option.any_eq_true ..).mp yes
  obtain ⟨f,_,_,_,idx,_,_,_,_,ordered⟩ := Wrapper.matchesGenerator gen
  have all : ∀ [m : Meaning], @Wrapper.AllGoals m p rows :=
    fun {_} g member => valid (List.all_eq_true.mp accepted g member)
  exact ⟨uniqueAt read,⟨f,rows,idx,ordered,@all⟩,
    fun base => Wrapper.allObservations read gen base (fun obs => @all (HostQuestions.Fixed.extend p obs base))⟩

/-- The byte-level entry can be called without a trusted program
    or a supplied interpretation of host operation symbols. -/
def decode (bs : List UInt8) : Option Schema.Program := do
  let tree ← Raw.jsonAt (bs.length+1) bs
  guard (Windows.CoreBytes.encode (bs.length+1) tree = some (Raw.packQuick bs))
  Schema.decode tree

def verifyBytes (bs : List UInt8) (i : Nat) (x : Layout) :=
  (decode bs).any fun p => verify p i x

theorem checked {bs : List UInt8} {i : Nat} {x : Layout}
    (yes : verifyBytes bs i x = true) :
    ∃ p, (∀ q, Represents bs q ↔ q = p) ∧
    (∃ f rows, p.fns[i]? = some f ∧ HostQuestions.goals p f = some rows ∧
      ∀ [m : Meaning], @Wrapper.AllGoals m p rows) ∧
    ∀ (base : Meaning) obs, @Wrapper.Correct (HostQuestions.Fixed.extend p obs base) p i obs := by
  obtain ⟨p,read,ok⟩ := (Option.any_eq_true ..).mp yes
  have dec : decode bs = Raw.decodeAll bs := by
    simp only [decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [dec] at read
  exact ⟨p,certified read ok⟩

#print axioms checked
#print axioms justified
#print axioms valid
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.WindowRows
