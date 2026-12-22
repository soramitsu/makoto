import SailCensus

/-! Validate the entire PC schedule as a path through the loaded image.
Conditional branches may choose either successor. Returns must consume
the exact address pushed by the most recent outstanding call. The entry
has one caller with the known sentinel address. This checks control flow
without evaluating flags, loading register values or running native code. -/
namespace NiuePay.SailPath
open RetailTrace (Piece emit stream consecutive select word)
open RetailTraceData (pieces pages)
open SailControl (Plan independent isBranch)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000

structure State where
  first : Nat
  second : Nat
  stack : List Nat
  deriving DecidableEq, Repr

def single (pc : Nat) (stack : List Nat) : State := ⟨pc,pc,stack⟩

def branch (pc : Nat) (stack : List Nat) : Plan → Option State
  | .ret => match stack with
    | [] => none
    | top :: rest => some (single top rest)
  | .jump target link => some (single target (if link then (pc+4)::stack else stack))
  | .compare target .. | .flags target .. | .test target .. => some ⟨pc+4,target,stack⟩

def located (pc : Nat) := RetailTraceData.ranges.any (RetailTrace.inside pc 1)

theorem location (pc : Nat) :
    located pc = true ↔ pc ∈ HiddenRegisters.sites.map Prod.fst := by
  rw [← RetailFetch.inventory]
  simp only [located,List.any_eq_true,RetailTrace.addresses,List.mem_flatMap]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  simp only [RetailTrace.inside,decide_eq_true_eq, RetailTrace.consecutive,List.mem_map,List.mem_range]
  constructor
  · intro h
    exact ⟨(pc-r.1)/4,by omega,by omega⟩
  · rintro ⟨i,hi,eq⟩
    omega

def step (s : State) (pc : Nat) : Option State :=
  if located pc && (s.first == pc || s.second == pc) then
    if SailCensus.marked pc then
      (independent pc (word pages pc)).bind (branch pc s.stack)
    else some (single (pc+4) s.stack)
  else none

/-- Relate the fast lookup to the projected C decoder at every listed site. -/
theorem site {pc w : Nat} (hit : (pc,w) ∈ HiddenRegisters.sites) (s : State)
    (ready : s.first = pc ∨ s.second = pc) :
    step s pc = if isBranch w then (SailControl.fromC pc w).bind (branch pc s.stack)
      else some (single (pc+4) s.stack) := by
  have w_eq : word pages pc = w :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp RetailFetch.words _ hit)).2
  have test : SailCensus.marked pc = isBranch w :=
    by have e := List.all_eq_true.mp SailCensus.inventory (pc,w) hit
       exact eq_of_beq e
  have go : (s.first == pc || s.second == pc) = true := by simp [ready]
  have known := (location pc).mpr (List.mem_map_of_mem (f := Prod.fst) hit)
  rw [step,known,Bool.true_and,if_pos go,test,w_eq]
  split
  · rename_i yes
    obtain ⟨_,_,hc,hi⟩ := SailSites.plans hit yes
    rw [hc,hi]
  · rfl

def run (pcs : List Nat) (s : State) := pcs.foldlM step s

theorem append (xs ys : List Nat) (s : State) :
    run (xs ++ ys) s = (run xs s).bind (run ys) := by
  simp only [run,List.foldlM_append]
  rfl

/-- A reusable check for a nonempty sequence of loop bodies. Both the
first transition and every subsequent transition must reach the same
state, including the entire pending return stack. -/
theorem loop {α : Type} {s t : State} (f : α → List Nat) (xs : List α)
    (nonempty : xs ≠ []) (ok : ∀ a ∈ xs, run (f a) s = some t ∧ run (f a) t = some t) :
    run (xs.flatMap f) s = some t := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [List.flatMap_cons,append,(ok a (by simp)).1,Option.bind_some]
    have same : ∀ a ∈ xs, run (f a) t = some t := fun a h => (ok a (by simp [h])).2
    clear ok nonempty
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,append,same b (by simp),Option.bind_some]
      exact ih fun c h => same c (by simp [h])

def check : Piece → State → Option State
  | .span pc n, s => run (consecutive pc n) s
  | .pair a b, s => (check a s).bind (check b)
  | .times n a, s => do
    guard (0 < n)
    let t ← check a s
    guard (check a t = some t)
    return t
  | .choices n _ a b, s => do
    guard (0 < n)
    let t ← check a s
    guard (check b s = some t ∧ check a t = some t ∧ check b t = some t)
    return t

theorem sound (p : Piece) {s t : State} (ok : check p s = some t) :
    run (emit p) s = some t := by
  induction p generalizing s t with
  | span => exact ok
  | pair a b ia ib =>
    rw [check,Option.bind_eq_some_iff] at ok
    obtain ⟨u,left,right⟩ := ok
    rw [emit,append,ia left,Option.bind_some,ib right]
  | times n a ia =>
    simp [check,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨pos,first,again⟩ := ok
    rw [emit,← List.flatMap_id]
    apply loop id _ (by simp [pos])
    intro body h
    rw [List.eq_of_mem_replicate h]
    exact ⟨ia first,ia again⟩
  | choices n bits a b ia ib =>
    simp [check,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨pos,first,other,again,last⟩ := ok
    rw [emit,← List.flatMap_id]
    apply loop id _ (by simp [select,pos])
    intro body h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    split
    · exact ⟨ib other,ib last⟩
    · exact ⟨ia first,ia again⟩

theorem expand (ps : List Piece) {s t : State} (ok : ps.foldlM (fun x a => check a x) s = some t) :
    run (stream ps) s = some t := by
  induction ps generalizing s with
  | nil => exact ok
  | cons a ps ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨u,left,right⟩ := Option.bind_eq_some_iff.mp ok
    rw [stream,List.flatMap_cons,append,sound a left,Option.bind_some]
    exact ih right

def entry := single 0x100177628 [0x340000000]
def done := single 0x340000000 []

theorem path : run (stream pieces) entry = some done := by
  apply expand
  decide +kernel

theorem controls :
    step (single 0 []) 0 = none ∧
    step (single 0x100177629 []) 0x100177629 = none ∧
    step entry 0x10017762c = none ∧
    step (single 0x100177640 []) 0x100177640 = some (single 0x100177080 [0x100177644]) ∧
    step (single 0x10017764c []) 0x10017764c = none ∧
    run [0x10017764c,0x100177648] (single 0x10017764c [0x340000000]) = none ∧
    check (.times 2 (.span 0x100177628 1)) entry = none ∧
    check (.choices 2 0 (.span 0x100177628 1) (.span 0x100177630 1)) entry = none := by
  decide +kernel

#print axioms location
#print axioms site
#print axioms loop
#print axioms sound
#print axioms expand
#print axioms path
#print axioms controls
end NiuePay.SailPath
