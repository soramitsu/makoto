import RemainingBound

/-! At the four SVE extension decoders the second early fault bounds
the two size bits. Tie that test to the exact operand program. -/
namespace NiuePay.RemainingExtension
open RemainingEffect RemainingRanges InnerChain InnerPaths InnerEntry
open InnerHandlers InnerRealized InnerEffects
open ExecutionWrites (Expr eval binary bit_test)
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option autoImplicit false
noncomputable section

def threshold (name : String) : Nat :=
  if name == "zdecode_SXTH_Z_P_Z__" || name == "zdecode_UXTH_Z_P_Z__" then 2
  else if name == "zdecode_SXTW_Z_P_Z__" || name == "zdecode_UXTW_Z_P_Z__" then 3
  else 0

def second : List Event → Option Expr
  | ⟨_,.raise _⟩ :: ⟨e,.raise _⟩ :: _ => some e
  | _ => none

def groups : List (Fin 3909) := [1465,1466,1712,1713]

def chosen (b : Option Binding) (test : Option Expr) : Option (Option Expr) :=
  match b with
  | some x => if x.target.source == Mode.extend then some test else none
  | none => none

def wanted (b : Option Binding) :=
  chosen b (b.map fun x => if threshold x.decoder = 2 then e56 else e146)

def found (b : Option Binding) (l : InnerCoverage.Location) := chosen b (second l.body.early)

theorem catalog : bindings.map wanted =
    List.zipWith found bindings (InnerCoverage.locations InnerJoin.inventory InnerPaths.inventory) :=
  by rfl

theorem required (j : Fin 3909) (i : Fin (decoder j).count) (b : Binding)
    (bound : bindings[(decoder j).offset+i.val]? = some (some b))
    (ext : b.target.source = .extend) :
    second (bodyAt j).early = some (if threshold b.decoder = 2 then e56 else e146) := by
  have dh : InnerJoin.inventory[j.val]? = some (decoder j) :=
    List.getElem?_eq_getElem (by rw [InnerJoin.count]; exact j.isLt)
  have ch : InnerPaths.inventory[j.val]? = some (bodyAt j) :=
    List.getElem?_eq_getElem (by rw [InnerPaths.count]; exact j.isLt)
  let n := (decoder j).offset+i.val
  have l : (InnerCoverage.locations InnerJoin.inventory InnerPaths.inventory)[n]? =
      some ⟨(decoder j).name,i.val,bodyAt j⟩ :=
    (InnerCoverage.locate _ _ _ InnerJoin.packed _ _ _ dh ch i).2
  have h := congrArg (fun xs : List (Option (Option Expr)) => xs[n]?) catalog
  change bindings[n]? = some (some b) at bound
  simp only [List.getElem?_map,List.getElem?_zipWith,bound,l,Option.map_some] at h
  simpa [chosen,wanted,found,ext] using h.symm

theorem failed {α : Type} (m : Machine α) (s t : Store α) (ev : List Event) (q : Expr)
    (path : source m ev s = .ok t) (h : second ev = some q) : holds m s false q = false := by
  apply InnerBuiltin.later m s t ev q _ path
  unfold second at h
  split at h
  · cases h
    exact ⟨_,_,_,rfl,_,_,rfl⟩
  · contradiction

theorem size {α : Type} (a : Environment α) (j : Fin 3909)
    (s t : Store (World α)) (i : Nat)
    (hit : InnerEntry.run a j s true = (t,.out (.call i))) :
    ∀ n : Nat, (n = 2 ∨ n = 3) →
      second (bodyAt j).early = some (if n = 2 then e56 else e146) →
      n ≤ sizeField a.regs := by
  intro n casesN guard
  have path := (selected_path a j s t i hit).1
  have f : (ExecutionOperands.slice ⟨22,2,by decide,by decide⟩
      (view a j false).lengths.word).toNat = sizeField a.regs := rfl
  rcases casesN with rfl | rfl
  · rw [if_pos rfl] at guard
    have no := failed _ _ _ _ _ path guard
    apply Classical.byContradiction
    intro bad
    have either : sizeField a.regs = 0 ∨ sizeField a.regs = 1 := by omega
    rcases either with q|q <;>
      simp [holds,e56,e54,e55,e11,eval,binary,frame,f,q] at no
  · rw [if_neg (by decide)] at guard
    have no := failed _ _ _ _ _ path guard
    simp [holds,e146,e37,e11,eval,binary,frame,f] at no
    omega

def covers (b : Binding) : Bool :=
  if b.target.source == Mode.extend then
    (threshold b.decoder == 2 || threshold b.decoder == 3) && RemainingRanges.inventory.all fun t =>
      t.number.val != b.program || t.mode != .extend || decide (t.minimum ≤ threshold b.decoder)
  else true

def rows := bindings.filterMap id

theorem complete : rows.all covers = true ∧
    (rows.filter fun b => b.target.source == Mode.extend).length = 20 := by decide +kernel

theorem discharged {α : Type} (a : Environment α) (j : Fin 3909)
    (s t : Store (World α)) (i : Nat)
    (hit : InnerEntry.run a j s true = (t,.out (.call i)))
    (b : Binding) (bound : bindings[(decoder j).offset+i]? = some (some b)) :
    Gate a.regs b := by
  by_cases ext : b.target.source = .extend
  · have lt : i < (decoder j).count := InnerJoin.in_range _ _ _ i
      (selected_path a j s t i hit).2
    have here : b ∈ rows :=
      List.mem_filterMap.mpr ⟨some b,List.mem_of_getElem? bound,rfl⟩
    have certified := List.all_eq_true.mp complete.1 b here
    simp only [covers,ext,beq_self_eq_true,↓reduceIte,Bool.and_eq_true] at certified
    intro ticket h eq mode
    have min := List.all_eq_true.mp certified.2 ticket h
    have ok : ticket.minimum ≤ threshold b.decoder := by simpa [eq,mode,ext] using min
    have casesN : threshold b.decoder = 2 ∨ threshold b.decoder = 3 := by
      simpa using certified.1
    exact Nat.le_trans ok (size a j s t i hit _ casesN (required j ⟨i,lt⟩ b bound ext))
  · exact automatically a.regs b ext

variable {ε : Type}

theorem reached (a : Environment State) (j : Fin 3909)
    (s t : Store (World State)) (i : Nat)
    (hit : InnerEntry.run a j s true = (t,.out (.call i))) (entry : fetch a j)
    (b : Binding) (bound : bindings[(decoder j).offset+i]? = some (some b))
    (plain : ordinary b = true)
    (sp : Nat) (left right : Nat → Nat) (x : InnerEnable.Input) (take : InnerEnable.Transfer ε)
    (feature : (x.sme || x.sve) = true) :
    InnerEntry.run a j s false = (t,.out (.call i)) ∧
    b.decoder = (decoder j).name ∧ b.localIndex = i ∧ b.target.name = (decoder j).target ∧
    ∃ (lt : i < (decoder j).count),
      let p := InnerJoin.lookup (decoder j) ⟨i,lt⟩
      b.program = p.index.val ∧
      ∃ (ok : OperandSites.atCall p a.regs) (args : Args) (after : Outcome (InnerEnable.Fault ε))
        (e : InnerReturns.Exit),
        args.length = b.target.arity ∧ valid args b.target.source ∧
        (∀ c, OperandSites.evaluate p a.regs ok c = some (.invoke args)) ∧
        execute false b.target args sp left x take t.state.2 = some after ∧
        execute true b.target args sp right x take t.state.2 = some after ∧
        InnerExitIndex.exits[(decoder j).offset+i]? = some e ∧
        InnerReturns.resume id e (raised after) after = (raised after,after) := by
  exact RemainingEffect.reached a j s t i hit entry b bound
    (RemainingRanges.certified a.regs (decoder j) i b bound plain
      (discharged a j s t i hit b bound)) sp left right x take feature

#print axioms discharged
#print axioms reached
#print axioms catalog
def extensionLabels :=
  (InnerJoin.labels (groups.map decoder)).map fun l => (l.decoder,l.ordinal,l.target)

theorem all_calls : extensionLabels =
    (rows.filter fun b => b.target.source == Mode.extend).map Binding.label := by rfl

#print axioms all_calls
#print axioms required
#print axioms failed
#print axioms size
#print axioms complete
end
end NiuePay.RemainingExtension
