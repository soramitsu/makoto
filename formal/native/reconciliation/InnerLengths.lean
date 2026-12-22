import ExecutionWrites
import ScalarScan

/-! Terminal matches in the Arm decoders. The surrounding decoder body
has reached the selector. A pending reply describes the result of a
normally entered execution routine, not the execution routine itself. -/
namespace NiuePay.InnerLengths
open ExecutionOperands ExecutionWrites
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Ask where
  | svl | sme | sm | nsvl
  deriving DecidableEq

structure State where
  word : Nat
  passed : Bool
  sme : Bool
  sm : Bool
  svl : Int
  nsvl : Int

def current (s : State) (streamOnly c : Bool) : List Ask × Int :=
  if streamOnly then ([.svl], s.svl)
  else
    let asks := if s.sme then [Ask.svl,.sme,.sm] else [.svl,.sme]
    let useSVL := if c then (if s.sme then s.sm.toNat == 1 else false) else s.sme && s.sm
    if useSVL then (asks,s.svl) else (asks ++ [.nsvl],s.nsvl)

theorem readings (s : State) (only : Bool) :
    current s only true = current s only false := by
  cases only <;> cases h : s.sme <;> cases g : s.sm <;> simp [current,h,g]

inductive Fallback where
  | unit | assertion
  deriving DecidableEq

inductive Exit where
  | quiet | assertion | undefined | call (index : Nat)
  deriving DecidableEq

def miss : Fallback → Exit
  | .unit => .quiet
  | .assertion => .assertion

inductive Arm where
  | direct (i : Nat)
  | nested (rows : List (Int × Nat)) (default : Fallback)
  deriving DecidableEq

structure Tree where
  rows : List (Int × Arm)
  default : Fallback
  deriving DecidableEq

variable {α : Type}

/-- Sequential match. Each row carries its literal and action. -/
def source (n : Int) (rows : List (Int × α)) : Option α :=
  (rows.find? fun r => r.1 == n).map Prod.snd

/-- A mismatch transfers to the next case. Success exits this group. -/
def compiled (n : Int) : List (Int × α) → Option α
  | [] => none
  | (tag,x)::rest => if !(n == tag) then compiled n rest else some x

def choose (c : Bool) (n : Int) (xs : List (Int × α)) :=
  if c then compiled n xs else source n xs

theorem chain (n : Int) (xs : List (Int × α)) :
    choose true n xs = choose false n xs := by
  simp only [choose,Bool.false_eq_true,↓reduceIte]
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,v⟩
    by_cases h : n = k
    · simp [compiled,source,h]
    · simp [compiled,source,h,Ne.symm h,ih]

def run (c : Bool) (t : Tree) (n m : Int) : Exit :=
  match choose c n t.rows with
  | none => miss t.default
  | some (.direct i) => .call i
  | some (.nested arms d) =>
    match choose c m arms with
    | none => miss d
    | some i => .call i

theorem tests (t : Tree) (n m : Int) : run true t n m = run false t n m := by
  simp only [run,chain]

def entries : Arm → List Nat
  | .direct i => [i]
  | .nested rows _ => rows.map Prod.snd

def indices (t : Tree) : List Nat := t.rows.flatMap fun row => entries row.2

theorem hit (n : Int) (xs : List (Int × α)) (x : α)
    (h : choose true n xs = some x) : ∃ k, (k,x) ∈ xs := by
  simp only [choose,↓reduceIte] at h
  induction xs with
  | nil => contradiction
  | cons r rs ih =>
    rcases r with ⟨k,v⟩
    rw [compiled] at h
    split at h
    · obtain ⟨j,m⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ m⟩
    · obtain rfl := Option.some.inj h
      exact ⟨k,by simp⟩

theorem called (t : Tree) (n m : Int) (i : Nat)
    (h : run true t n m = .call i) : i ∈ indices t := by
  rw [run] at h
  cases g : choose true n t.rows with
  | none => cases d : t.default <;> simp [g,d,miss] at h
  | some a =>
    obtain ⟨j,mem⟩ := hit _ _ _ g
    refine List.mem_flatMap.mpr ⟨(j,a),mem,?_⟩
    rw [g] at h
    cases a with
    | direct k => simpa [entries,eq_comm] using h
    | nested rows d =>
      cases e : choose true m rows with
      | none => simp [e] at h; cases d <;> contradiction
      | some v =>
        obtain ⟨k,r⟩ := hit _ _ _ e
        simp [e] at h
        subst v
        exact List.mem_map.mpr ⟨(k,i),r,rfl⟩

inductive Mode where
  | length (streamOnly : Bool)
  | size (t : Trace) (readVL : Bool)
  | insert

structure Row where
  mode : Mode
  sail : Tree
  emitted : Tree
  offset : Nat
  count : Nat

def imm5 : Field := ⟨16,5,by decide,by decide⟩
def imm4 : Field := ⟨11,4,by decide,by decide⟩

def low (s : State) (c : Bool) : Int :=
  if c then (Scalar.scan true 5 (selected imm5 s.word) 0 6).getD 5
  else ((Scalar.findSet false (slice imm5 s.word)).getD 5 : Nat)

theorem scan (s : State) : low s true = low s false := by
  simp [low,selected_eq]
  exact congrArg (fun o : Option Int => o.getD 5) (Scalar.low_all (slice imm5 s.word)).1

def indexSize (c : Bool) (s : State) : Int :=
  let hi := if c then (selected imm4 s.word >>> 3) &&& 1
            else ((slice imm4 s.word).getLsbD 3).toNat
  if hi == 1 then 128 else 64

theorem idx (s : State) : indexSize true s = indexSize false s := by
  have h : ∀ x : BitVec 4, x.toNat >>> 3 &&& 1 = (x.getLsbD 3).toNat := by decide
  simp only [indexSize,Bool.false_eq_true,↓reduceIte,selected_eq]
  exact congrArg (fun k : Nat => if k == 1 then (128 : Int) else 64) (h (slice imm4 s.word))

def frame (s : State) : Frame := ⟨s.word,s.passed,fun _ _ => 0⟩

def size (s : State) (c : Bool) (t : Trace) : Int :=
  let r := if c then stores (frame s) t.events 0 none else winner (frame s) t.events 0
  (r.map Prod.snd).getD 0

theorem final_size (s : State) (t : Trace) :
    ∃ i n, winner (frame s) t.events 0 = some (i,n) ∧ ∀ c, size s c t = n := by
  obtain ⟨⟨i,n⟩,h⟩ := written (frame s) t.start t.tail
  change winner (frame s) t.events 0 = some (i,n) at h
  exact ⟨i,n,h,fun c => by cases c <;> simp [size,transfer,h]⟩

def select (s : State) (c : Bool) (r : Row) : List Ask × Exit :=
  let t := if c then r.emitted else r.sail
  match r.mode with
  | .length only =>
    let reply := current s only c
    (reply.1,run c t reply.2 0)
  | .size tr readVL =>
    let reply := if readVL then current s false c else ([],0)
    if tr.gated && !s.passed then ([],.quiet)
    else (reply.1,run c t (size s c tr) reply.2)
  | .insert =>
    if low s c > 3 then ([],.undefined)
    else ([],run c t (8 * 2^(low s c).toNat) (indexSize c s))

/-- Only the insert instruction has source arms removed by the compiler.
The guard above permits four sizes and the high bit permits two indices. -/
def Pruned (a b : Tree) : Prop :=
  ∀ k : Fin 4, ∀ high : Bool,
    run true b (8*2^k.val) (if high then 128 else 64) =
    run false a (8*2^k.val) (if high then 128 else 64)

def Aligned (r : Row) : Prop :=
  match r.mode with
  | .insert => Pruned r.sail r.emitted
  | _ => r.sail = r.emitted

theorem selectors (s : State) (r : Row) (h : Aligned r) : select s true r = select s false r := by
  unfold Aligned at h
  cases mode : r.mode with
  | length only =>
    simp [mode] at h
    simp [select,mode,h,readings,tests]
  | size tr readVL =>
    obtain ⟨_,n,_,eq⟩ := final_size s tr
    simp [mode] at h
    simp [select,mode,h,readings,tests,eq]
  | insert =>
    simp [mode] at h
    simp only [select,mode,scan,idx,Bool.false_eq_true,↓reduceIte]
    by_cases bad : low s false > 3
    · simp [bad]
    have bound : (low s false).toNat < 4 := by omega
    have q := h ⟨_,bound⟩ ((slice imm4 s.word).getLsbD 3)
    cases val : (slice imm4 s.word).getLsbD 3 <;>
      simp [bad,indexSize,val] at q ⊢ <;> exact q

theorem local_index (s : State) (r : Row) (i : Nat)
    (seq : indices r.emitted = List.range r.count) (hit : (select s true r).2 = .call i) :
    i < r.count := by
  have mem : i ∈ indices r.emitted := by
    cases mode : r.mode with
    | length only =>
      exact called r.emitted (current s only true).2 0 i (by simpa [select,mode] using hit)
    | size tr readVL =>
      simp only [select,mode,↓reduceIte] at hit
      split at hit <;> first | contradiction | exact called _ _ _ _ hit
    | insert =>
      simp only [select,mode,↓reduceIte] at hit
      split at hit <;> first | contradiction | exact called _ _ _ _ hit
  exact List.mem_range.mp (seq ▸ mem)

/-- Route preserves the call coordinate even if the selected execution
function sets the pending flag. Pre-call assertions must have succeeded. -/
inductive Transfer where
  | unit | assertion | exception
  deriving DecidableEq

def finish (c : Bool) (pending : Nat → Bool) : Exit → Transfer
  | .quiet => .unit
  | .assertion => .assertion
  | .undefined => .exception
  | .call i =>
    if c then (if pending i then .exception else .unit)
    else if !pending i then .unit else .exception

theorem propagated (pending : Nat → Bool) (x : Exit) :
    finish true pending x = finish false pending x := by
  cases x with
  | call i => cases h : pending i <;> simp [finish,h]
  | _ => rfl


def simple (t : Tree) : Bool :=
  t.default == .unit && t.rows.all fun row =>
    match row.2 with
    | .direct _ => true
    | _ => false

theorem simple_ok (t : Tree) (h : simple t = true) (n m : Int) :
    run true t n m ≠ .assertion := by
  obtain ⟨d,arms⟩ := Bool.and_eq_true _ _ |>.mp h
  rw [beq_iff_eq] at d
  cases v : choose true n t.rows with
  | none => simp [run,v,d,miss]
  | some a =>
    obtain ⟨k,mem⟩ := hit _ _ _ v
    have direct := List.all_eq_true.mp arms (k,a) mem
    cases a with
    | direct j => simp [run,v]
    | nested => contradiction

def present (t : Tree) (e : Expr) : Bool :=
  match e with
  | .num n =>
    match choose true n t.rows with
    | some (.direct _) => true
    | some (.nested _ d) => d == .unit
    | none => false
  | _ => false

theorem present_ok (s : Frame) (t : Tree) (e : Expr) (h : present t e = true) (m : Int) :
    run true t (eval s false e) m ≠ .assertion := by
  cases e <;> try contradiction
  case num n =>
    cases v : choose true n t.rows with
    | none => simp [present,v] at h
    | some a =>
      cases a with
      | direct => simp [run,eval,v]
      | nested rows d =>
        simp [present,v] at h
        cases w : choose true m rows <;> simp [run,eval,v,h,miss,w]

/-- Finite invariant for the assertion defaults at selector joins. -/
def Guarded (r : Row) : Prop :=
  match r.mode with
  | .length _ => simple r.emitted = true
  | .size tr _ => tr.events.all (fun w => present r.emitted w.value) = true
  | .insert => ∀ k : Fin 4, ∀ high : Bool,
      run true r.emitted (8*2^k.val) (if high then 128 else 64) ≠ .assertion

theorem avoids (s : State) (r : Row) (guarded : Guarded r) :
    (select s true r).2 ≠ .assertion := by
  unfold Guarded at guarded
  cases mode : r.mode with
  | length only =>
    simp only [mode] at guarded
    exact simple_ok _ guarded (current s only true).2 0
      |> fun h => by simpa only [select,mode,↓reduceIte] using h
  | size tr withVL =>
    simp only [mode] at guarded
    obtain ⟨i,n,h,eq⟩ := final_size s tr
    obtain ⟨w,atW,_,v⟩ := winning_write _ _ _ _ _ h
    have mem := List.mem_of_getElem? atW
    have ok := List.all_eq_true.mp guarded w mem
    have safe := present_ok (frame s) r.emitted w.value ok
    rw [v] at safe
    simp only [select,mode,↓reduceIte,eq]
    split
    · simp
    · exact safe _
  | insert =>
    simp only [mode] at guarded
    simp only [select,mode,↓reduceIte]
    split
    · simp
    · have bound : (low s true).toNat < 4 := by omega
      simp only [indexSize,↓reduceIte]
      split
      · exact guarded ⟨_,bound⟩ true
      · exact guarded ⟨_,bound⟩ false

structure Certified where
  row : Row
  ok : Aligned row
  guarded : Guarded row
  ordered : indices row.emitted = List.range row.count
  bound : row.offset + row.count ≤ 11235

def Correct (r : Row) : Prop :=
  ∀ (s : State) (pending : Nat → Bool),
    select s true r = select s false r ∧
    (select s true r).2 ≠ .assertion ∧
    finish true pending (select s true r).2 = finish false pending (select s false r).2 ∧
    ∀ i, (select s false r).2 = .call i → i < r.count ∧ r.offset + i < 11235

theorem terminal (d : Certified) : Correct d.row := by
  intro s pending
  have h := selectors s d.row d.ok
  refine ⟨h,avoids s _ d.guarded,by rw [h,propagated],?_⟩
  intro i atSite
  have selected := local_index s d.row i d.ordered (by rw [h]; exact atSite)
  have := d.bound
  exact ⟨selected,by omega⟩

#print axioms avoids
#print axioms propagated
#print axioms terminal
#print axioms readings
#print axioms chain
#print axioms tests
#print axioms called
#print axioms scan
#print axioms idx
#print axioms final_size
#print axioms selectors
#print axioms local_index
end NiuePay.InnerLengths
