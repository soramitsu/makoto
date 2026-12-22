import InnerJoinRows
import PathRows
import InnerRows
import InnerReturns

/-! Use a single coordinate for the normalized decoder, its offset in
the ordered operand table and its conditional transfer. -/
namespace NiuePay.InnerChain
open OperandMachine InnerJoin InnerPaths
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
noncomputable section

variable {σ : Type}

def enter (m : Machine σ) (d : Decoder) (body : Code) (r : Registers) (l : Lengths)
    (c : Bool) (s : Store σ) :=
  follow {m with lengths := inputs r l} body c (select d r l c).2 s

theorem paths (m : Machine σ) (same : Implements m)
    (d : Decoder) (body : Code) (r : Registers) (l : Lengths) (s : Store σ) :
    enter m d body r l true s = enter m d body r l false s := by
  unfold enter
  rw [selectors]
  exact same_path {m with lengths := inputs r l} same _ _ _

def decoder (j : Fin 3909) :=
  InnerJoin.inventory.get ⟨j.val,by rw [InnerJoin.count]; exact j.isLt⟩

def bodyAt (j : Fin 3909) :=
  InnerPaths.inventory.get ⟨j.val,by rw [InnerPaths.count]; exact j.isLt⟩

theorem calls (m : Machine σ) (same : Implements m) (j : Fin 3909)
    (r : Registers) (l : Lengths) (s t : Store σ) (i : Nat)
    (hit : enter m (decoder j) (bodyAt j) r l false s = (t,.out (.call i))) :
    enter m (decoder j) (bodyAt j) r l true s = (t,.out (.call i)) ∧
    ∃ (lt : i < (decoder j).count),
      (labels InnerJoin.inventory)[(decoder j).offset + i]? = some (tag (decoder j) i) ∧
      ∀ ok : OperandSites.atCall (lookup (decoder j) ⟨i,lt⟩) r,
        ∃ vs, vs.length = (lookup (decoder j) ⟨i,lt⟩).program.2.length ∧
        ∀ c, OperandSites.evaluate (lookup (decoder j) ⟨i,lt⟩) r ok c = some (.invoke vs) := by
  have src := (at_call hit).2
  have bound := in_range _ _ _ _ src
  have member : decoder j ∈ InnerJoin.inventory := List.get_mem _ _
  refine ⟨(paths m same _ _ _ _ _).trans hit, bound, ?_, fun ok => ?_⟩
  · exact coordinate _ packed _ member ⟨i,bound⟩
  · exact (invoke _ member r l ⟨i,bound⟩ src ok).2.2

/-- The concrete count family has exactly one feature test and either
one call or the five branches of the same CurrentVL switch. -/
structure Family64 where
  index : Fin 3909
  name : String
  target : String
  span : String
  offset : Fin 11235
  multi : Bool
  bound : multi = true → offset.val + 5 ≤ 11235
  choices : List InnerEffects.Site
  tails : List (List InnerReturns.Op)

def dec (g : Family64) : Decoder :=
  ⟨g.name,g.target,if h : g.multi then .multiple (InnerLengths.proof0 g.offset.val (g.bound h))
    else .single g.offset false⟩

def body (g : Family64) : Code :=
  ⟨[⟨InnerPaths.e5,.raise (.error "Undefined" "" g.span)⟩],[]⟩

def ready (m : Machine σ) (s : Store σ) (l : Lengths) : Bool :=
  ExecutionWrites.test (m.read s "state.zHaveSVE" []) || l.sme

def which (multi : Bool) (vl : Nat) : Nat :=
  if multi then if vl = 128 then 0 else if vl = 256 then 1 else if vl = 512 then 2
    else if vl = 1024 then 3 else 4
  else 0

def lengthOf (l : Lengths) := if l.sme && l.sm then l.svl else l.nsvl

theorem chooser (g : Family64) (r : Registers) (l : Lengths) (vl : Nat)
    (legal : vl ∈ InnerEffects.lengths) (value : lengthOf l = (vl : Int)) :
    (select (dec g) r l false).2 = .call (which g.multi vl) := by
  have hv : (InnerLengths.current (inputs r l) false false).2 = (vl : Int) := by
    cases a : l.sme <;> cases b : l.sm <;>
      simpa [lengthOf,InnerLengths.current,inputs,a,b] using value
  by_cases h : g.multi = true
  · simp only [select,dec,h,dif_pos,InnerLengths.proof0,InnerLengths.row0,InnerLengths.select,
      Bool.false_eq_true,↓reduceIte,hv]
    simp [InnerEffects.lengths] at legal
    rcases legal with rfl|rfl|rfl|rfl|rfl <;> decide
  · simp [select,dec,h,which]

theorem dispatch (m : Machine σ) (g : Family64) (r : Registers) (l : Lengths)
    (s : Store σ) (c : Bool) :
    enter m (dec g) (body g) r l c s =
    if ready m s l then (s,.out (select (dec g) r l false).2)
    else (s,.exception (.error "Undefined" "" g.span)) := by
  have eqsel : select (dec g) r l c = select (dec g) r l false := by
    cases c
    · rfl
    · exact selectors _ _ _
  have gate : holds {m with lengths := inputs r l} s false InnerPaths.e5 = !ready m s l := by
    unfold ready
    cases h : l.sme <;> by_cases z : m.read s "state.zHaveSVE" [] = 0 <;>
      simp [holds, InnerPaths.e5, InnerPaths.e4, InnerPaths.e3, InnerPaths.e2,
        InnerPaths.e1, InnerPaths.e0, ExecutionWrites.eval, frame, inputs,
        ExecutionWrites.binary,ExecutionWrites.bit,ExecutionWrites.test,h,z]
  unfold enter
  rw [eqsel]
  cases c <;> cases rdy : ready m s l <;> cases out : (select (dec g) r l false).2 <;>
    simp [follow,body,source,generated,sourceAction,generatedAction,test_agreement,
      gate,rdy,checkArm,encode]


open InnerEffects ExecutionOperands

def validAt (g : Family64) (vl : Nat) : Bool :=
  let i := which g.multi vl
  match g.choices[i]?, g.tails[i]? with
  | some s, some _ =>
    decide (s.decoder = g.name ∧ s.target = g.target ∧ s.call = i ∧
      s.ordinal = g.offset.val + i) &&
    (if variableLength s.source then lengths.contains vl else s.length == vl)
  | _, _ => false

def trapped {ε : Type} : Outcome ε → Bool
  | .done _ => false
  | .trapped _ _ => true

/-- A callee trap survives the checked return, and a normal callee can
reach the unit result without a spurious pending exception. -/
def emittedReturn {ε : Type} (ops : List InnerReturns.Op) (after : Outcome ε) :=
  InnerReturns.resume id ⟨ops, .inl []⟩ (trapped after) after

theorem returns {ε : Type} (ops : List InnerReturns.Op) (after : Outcome ε) :
    emittedReturn ops after = (trapped after, after) := by
  cases after <;> simp [emittedReturn,InnerReturns.resume,trapped,InnerReturns.cleanup id (fun _ => rfl)]

def Linked (g : Family64) : Prop :=
  decoder g.index = dec g ∧ bodyAt g.index = body g ∧
  lengths.all (validAt g) = true ∧ ∀ s ∈ g.choices, s ∈ sites

theorem disabled (m : Machine σ) (g : Family64) (h : Linked g) (r : Registers)
    (l : Lengths) (s : Store σ) (no : ready m s l = false) (c : Bool) :
    enter m (decoder g.index) (bodyAt g.index) r l c s =
      (s,.exception (.error "Undefined" "" g.span)) := by
  rw [h.1,h.2.1,dispatch,no]
  rfl

theorem execute {ε : Type} (m : Machine σ) (g : Family64) (h : Linked g)
    (r : Registers) (l : Lengths) (s : Store σ) (yes : ready m s l = true)
    (vl : Nat) (legalVL : vl ∈ lengths) (value : lengthOf l = (vl : Int))
    (left right : Nat → Nat) (before : Outcome ε) :
    ∃ (site : Site) (ops : List InnerReturns.Op) (after : Outcome ε),
      let a := decode site r.word.toNat vl
      site ∈ sites ∧ site.decoder = g.name ∧ site.target = g.target ∧
      site.ordinal = g.offset.val + site.call ∧ g.tails[site.call]? = some ops ∧
      (∀ c, enter m (decoder g.index) (bodyAt g.index) r l c s = (s,.out (.call site.call))) ∧
      Fixed.rows[site.row]? = some (schema site) ∧
      sailCall r.word.toNat (fun _ => ()) 0 (schema site) = parameters site.source a ∧
      cCall r.word.toNat (fun _ => ()) 0 (schema site) = some (parameters site.source a) ∧
      run false true site.source a left (fromSail vl a.size)[a.pattern.toNat]? before = some after ∧
      run true false site.emitted a right (fromC vl a.size)[a.pattern.toNat]? before = some after ∧
      emittedReturn ops after = (trapped after,after) := by
  have ok := List.all_eq_true.mp h.2.2.1 vl legalVL
  simp only [validAt] at ok
  split at ok
  · rename_i site ops a b
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨d,t,i,atIndex⟩,selected⟩ := ok
    have sel : Selected site vl := by
      simpa [Selected,List.contains_iff_mem,apply_ite] using selected
    have member := h.2.2.2 site (List.mem_of_getElem? a)
    obtain ⟨row,src,gen⟩ := both_calls site member r.word.toNat vl sel
    obtain ⟨after,u,v⟩ := every_site site member r.word.toNat vl sel left right before
    refine ⟨site,ops,after,member,d,t,by rw [atIndex,i],by rw [i,b],?_,row,src,gen,u,v,returns ops after⟩
    intro c
    rw [h.1,h.2.1,dispatch,yes,chooser g r l vl legalVL value,i]
    rfl
  · contradiction

#print axioms paths
#print axioms calls
#print axioms chooser
#print axioms dispatch
#print axioms returns
#print axioms disabled
#print axioms execute
end
end NiuePay.InnerChain

