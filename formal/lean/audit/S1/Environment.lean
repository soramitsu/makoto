import Heap
import Soundness
import Words

/-! Environment HeapOp semantics, language §8.11 and verification §9.8.
    Each capture observes a fresh ordered list (the interpreter's map in
    iteration order). Lookup reads only the image and the name. -/
namespace Makoto.S1.Environment

abbrev Byte := Fin 256
abbrev Bytes := List Byte
abbrev Entries := List (Bytes × Bytes)
abbrev Oracle := Nat → Entries
abbrev Buffer := Heap.Vec Byte
abbrev maxSize : Nat := 2 ^ 63 - 1

def ValidName (key : Bytes) : Prop := key ≠ [] ∧ 0 ∉ key ∧ 61 ∉ key
instance (key : Bytes) : Decidable (ValidName key) := by unfold ValidName; infer_instance

def Valid (env : Entries) : Prop :=
  ∀ pair ∈ env, ValidName pair.1 ∧ 0 ∉ pair.2
instance (env : Entries) : Decidable (Valid env) := by unfold Valid; infer_instance

def encode (env : Entries) : Bytes :=
  env.flatMap fun pair => pair.1 ++ 61 :: (pair.2 ++ [0])

-- Validate the whole observation and measure it before modifying the
-- vector. An insufficient capacity is a successful size query.
def capture (env : Entries) (v : Buffer) : Int × Buffer :=
  let image := encode env
  if Valid env ∧ image.length ≤ maxSize then
    (image.length, if image.length ≤ v.cap then ⟨image,v.cap⟩ else v)
  else (-22,v)

-- Match precisely the requested name followed by '='. Values may contain '='.
def matchName : Bytes → Bytes → Option Bytes
  | [], b :: rest => if b = 61 then some rest else none
  | a :: key, b :: rest => if a = b then matchName key rest else none
  | _, [] => none

-- Accumulate the pending record in reverse order. Only a NUL can
-- complete it. A malformed or nonmatching record does not hide later ones.
def scan (name : Bytes) : Bytes → Bytes → Option Bytes
  | _, [] => none
  | pending, b :: rest =>
    if b = 0 then
      match matchName name pending.reverse with
      | some v => some v
      | none => scan name [] rest
    else scan name (b :: pending) rest

variable {name key value data pending out : Bytes} {env : Entries} {v : Buffer}

private theorem match_bound (h : matchName name data = some value) :
    value.length ≤ data.length := by
  induction name generalizing data with
  | nil =>
    cases data with
    | nil => contradiction
    | cons b rest =>
      simp only [matchName] at h
      split at h <;> cases h
      simp
  | cons a name ih =>
    cases data with
    | nil => contradiction
    | cons b rest =>
      simp only [matchName] at h
      split at h
      · exact Nat.le_succ_of_le (ih h)
      · contradiction

theorem scan_bound (h : scan name pending data = some value) :
    value.length ≤ pending.length + data.length := by
  induction data generalizing pending with
  | nil => contradiction
  | cons b rest ih =>
    rw [scan] at h
    split at h
    · cases found : matchName name pending.reverse with
      | none =>
        rw [found] at h
        have := ih h
        simp at this ⊢
        omega
      | some ys =>
        rw [found] at h
        cases h
        have := match_bound found
        simp at this
        omega
    · have := ih h
      simp at this ⊢
      omega

private theorem scan_row (row suffix : Bytes) (ok : 0 ∉ row) :
    scan name pending (row ++ 0 :: suffix) =
      match matchName name (pending.reverse ++ row) with
      | some v => some v
      | none => scan name [] suffix := by
  induction row generalizing pending with
  | nil => simp [scan]
  | cons b row ih =>
    have ne : b ≠ 0 := fun eq => ok (by rw [eq]; simp)
    have tail : 0 ∉ row := fun h => ok (List.mem_cons_of_mem _ h)
    simp [scan,ne,ih tail]

private theorem exact_name (hn : 61 ∉ name) (hk : 61 ∉ key) :
    matchName name (key ++ 61 :: value) = if key = name then some value else none := by
  induction name generalizing key with
  | nil =>
    cases key with
    | nil => rfl
    | cons b key =>
      have ne : b ≠ 61 := fun eq => hk (by rw [eq]; simp)
      simp [matchName,ne]
  | cons a name ih =>
    cases key with
    | nil =>
      have ne : a ≠ 61 := fun eq => hn (by rw [eq]; simp)
      simp [matchName,ne]
    | cons b key =>
      by_cases eq : a = b
      · subst b
        simp [matchName,ih (fun h => hn (List.mem_cons_of_mem a h))
          (fun h => hk (List.mem_cons_of_mem a h))]
      · simp [matchName,eq,Ne.symm eq]

def first (name : Bytes) : Entries → Option Bytes
  | [] => none
  | (key,value) :: env => if key = name then some value else first name env

theorem scan_encode (ok : Valid env) (hn : ValidName name) :
    scan name [] (encode env) = first name env := by
  induction env with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨key,value⟩ := pair
    obtain ⟨hk,hv⟩ := ok _ List.mem_cons_self
    have good : Valid env := fun p m => ok p (List.mem_cons_of_mem _ m)
    have row : 0 ∉ (key ++ 61 :: value) := by
      simp [show 0 ∉ key from hk.2.1,show 0 ∉ value from hv,show (0 : Byte) ≠ 61 by decide]
    have encoded : encode ((key,value) :: env) =
        (key ++ 61 :: value) ++ 0 :: encode env := by simp [encode]
    rw [encoded,scan_row _ _ row,first]
    have eq := exact_name (value := value) hn.2.2 (show 61 ∉ key from hk.2.2)
    rw [List.reverse_nil,List.nil_append,eq]
    by_cases hit : key = name <;> simp [hit,ih good]

def fill (value out : Bytes) : Bytes :=
  value.take out.length ++ out.drop value.length

theorem fill_spec (value out : Bytes) :
    (fill value out).length = out.length ∧
    (∀ i, i < out.length → i < value.length → (fill value out)[i]? = value[i]?) ∧
    ∀ i, value.length ≤ i → (fill value out)[i]? = out[i]? := by
  unfold fill
  refine ⟨by simp; omega,?_,?_⟩
  · intro i hi hv
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt hi]
  · intro i hi
    by_cases full : out.length ≤ value.length
    · have tail : out.drop value.length = [] := List.drop_eq_nil_of_le full
      simp [tail, List.getElem?_eq_none (show out.length ≤ i by omega),
        List.getElem?_eq_none (show (value.take out.length).length ≤ i by simp; omega)]
    · rw [List.getElem?_append_right (by simp; omega),List.length_take,
        Nat.min_eq_right (by omega),List.getElem?_drop,Nat.add_sub_of_le hi]

def lookup (data name out : Bytes) : Int × Bytes :=
  if ValidName name then
    match scan name [] data with
    | some value => (value.length,fill value out)
    | none => (-2,out)
  else (-22,out)

-- The interpretation of the two-input symbol in §9.8. Neither out nor
-- the live environment is an argument.
abbrev Interpretation := Bytes → Bytes → Int
def status (data name : Bytes) : Int := (lookup data name []).1

theorem independent (data name out : Bytes) : (lookup data name out).1 = status data name := by
  unfold status lookup
  split
  · cases scan name [] data <;> rfl
  · rfl

theorem roundtrip (ok : Valid env) (size : (encode env).length ≤ maxSize)
    (room : (encode env).length ≤ v.cap) (hn : ValidName name) (out : Bytes) :
    capture env v = (Int.ofNat (encode env).length,⟨encode env,v.cap⟩) ∧
    lookup (capture env v).2.elems name out =
      match first name env with
      | some x => (Int.ofNat x.length,fill x out)
      | none => (-2,out) := by
  simp [capture,ok,size,room,lookup,hn,scan_encode ok hn]

theorem short (ok : Valid env) (size : (encode env).length ≤ maxSize)
    (lack : v.cap < (encode env).length) : capture env v = (Int.ofNat (encode env).length,v) := by
  simp [capture,ok,size,Nat.not_le.mpr lack]

theorem refused (h : ¬ Valid env ∨ maxSize < (encode env).length) :
    capture env v = (-22,v) := by
  have bad : ¬ (Valid env ∧ (encode env).length ≤ maxSize) := by
    rintro ⟨ok,size⟩
    exact h.elim (fun invalid => invalid ok) (Nat.not_lt.mpr size)
  simp [capture,bad]

private theorem fits {x : Nat} (le : x ≤ maxSize) : Ty.i64.Fits x := by
  have lo : Ty.i64.min ≤ 0 := by decide
  have hi : (maxSize : Int) ≤ Ty.i64.max := by decide
  unfold Ty.Fits
  omega

theorem capture_spec (env : Entries) (good : v.Wf) :
    Ty.i64.Fits (capture env v).1 ∧ (capture env v).2.Wf ∧ (capture env v).2.cap = v.cap := by
  simp only [capture]
  split
  · rename_i valid
    split
    · rename_i room
      exact ⟨fits valid.2,⟨room,good.2⟩,rfl⟩
    · exact ⟨fits valid.2,good,rfl⟩
  · exact ⟨show Ty.i64.Fits (-22) by decide,good,rfl⟩

-- An interpreter byte slice cannot exceed the signed pointer extent.
-- This suffices even on arbitrary, non-canonical input images.
theorem lookup_spec (extent : data.length ≤ maxSize) (name out : Bytes) :
    Ty.i64.Fits (lookup data name out).1 ∧ -22 ≤ (lookup data name out).1 ∧
    (lookup data name out).2.length = out.length := by
  unfold lookup
  split
  · cases h : scan name [] data with
    | none => exact ⟨show Ty.i64.Fits (-2) by decide,show (-22 : Int) ≤ -2 by decide,rfl⟩
    | some xs =>
      have bound := scan_bound h
      simp at bound
      exact ⟨fits (Nat.le_trans bound extent),show (-22 : Int) ≤ xs.length by omega,
        (fill_spec xs out).1⟩
  · exact ⟨show Ty.i64.Fits (-22) by decide,Int.le_refl _,rfl⟩

inductive Call where
  | vecEnvCopy (v : Buffer)
  | envLookup (data name out : Bytes)

inductive Reply where
  | captured (code : Int) (v : Buffer)
  | looked (code : Int) (bytes : Bytes)

def Reply.code : Reply → Int
  | .captured k _ | .looked k _ => k

def draws : Call → Nat
  | .vecEnvCopy _ => 1
  | .envLookup .. => 0

-- Failure of effect admission differs from an unsuccessful host observation.
def run (enabled : Bool) (oracle : Oracle) (next : Nat) : Call → Option (Reply × Nat)
  | .vecEnvCopy v =>
    if enabled then
      let (code,w) := capture (oracle next) v
      some (.captured code w,next + 1)
    else none
  | .envLookup data name out =>
    let (code,bytes) := lookup data name out
    some (.looked code bytes,next)

def Pre (enabled : Bool) : Call → Prop
  | .vecEnvCopy v => enabled = true ∧ v.Wf
  | .envLookup data name out =>
    data.length ≤ maxSize ∧ name.length ≤ Heap.usizeMax ∧ out.length ≤ Heap.usizeMax

-- The standard capture clause is true. It grants just result and vector
-- well-formedness. The lookup always returns at least -22. In addition
-- §9.8 records an equation at the input versions using a single function
-- interpretation. No equation for the contents of the output is exported.
def Post (f : Interpretation) : Call → Reply → Prop
  | .vecEnvCopy _, .captured code w => Ty.i64.Fits code ∧ w.Wf
  | .envLookup data name out, .looked code bytes =>
    Ty.i64.Fits code ∧ -22 ≤ code ∧ code = f data name ∧ bytes.length = out.length
  | _, _ => False

theorem same_result {f : Interpretation} {left right : Reply} {a b : Bytes}
    (l : Post f (.envLookup data name a) left) (r : Post f (.envLookup data name b) right) :
    left.code = right.code := by
  cases left <;> cases right <;> try contradiction
  exact l.2.2.1.trans r.2.2.1.symm

theorem run_spec {enabled : Bool} {call : Call} (h : Pre enabled call)
    (oracle : Oracle) (next : Nat) :
    ∃ r, run enabled oracle next call = some (r,next + draws call) ∧ Post status call r := by
  cases call with
  | vecEnvCopy v =>
    have valid := capture_spec (oracle next) h.2
    rw [h.1]
    exact ⟨_,rfl,valid.1,valid.2.1⟩
  | envLookup data name out =>
    have valid := lookup_spec h.1 name out
    exact ⟨_,rfl,valid.1,valid.2.1,independent data name out,valid.2.2⟩

structure State (S : Type) where
  frame : S
  enabled : Bool
  oracle : Oracle
  next : Nat

variable {S : Type} {V : Type}

def store (s : State S) (write : S → Reply → S) (r : Reply) (n : Nat) : State S :=
  { s with frame := write s.frame r, next := n }

def step (fault : Fault) (read : S → Call) (write : S → Reply → S) (s : State S) :
    Except Fault (State S) :=
  match run s.enabled s.oracle s.next (read s.frame) with
  | none => .error fault
  | some (r,n) => .ok (store s write r n)

def op (fault : Fault) (read : S → Call) (write : S → Reply → S) : Op (State S) where
  run s result := step fault read write s = result
  domain s := Pre s.enabled (read s.frame)
  post s t := ∃ r n, Post status (read s.frame) r ∧ t = store s write r n
  valid := by
    intro s h
    obtain ⟨r,done,spec⟩ := run_spec h s.oracle s.next
    have ok : step fault read write s = .ok (store s write r (s.next + draws (read s.frame))) :=
      by simp [step,done]
    exact ⟨⟨_,ok⟩,fun _ result => ⟨_,result.symm.trans ok,r,_,spec,rfl⟩⟩

-- Instantiate a symbolic proof uniform in the lookup interpretation with
-- the actual two-input status function. No continuation can inspect the
-- host-observation cursor to infer that a later capture must be the same.
theorem wp_sound {p : Program (State S) V} {caller : Nat × State S} {fault : Fault}
    {read : S → Call} {write : S → Reply → S} {s : State S}
    {q : Interpretation → S1.Post (State S) V}
    (h : Pre s.enabled (read s.frame))
    (proof : ∀ f r, Post f (read s.frame) r → ∀ n, q f (store s write r n) .next) :
    wp p caller (.act (op fault read write)) (q status) s := by
  refine ⟨h,?_⟩
  rintro _ ⟨r,n,post,rfl⟩
  exact proof status r post n

theorem run_ok {p : Program (State S) V} {fault : Fault}
    {read : S → Call} {write : S → Reply → S} {s : State S} {r : Reply} {n : Nat}
    (done : run s.enabled s.oracle s.next (read s.frame) = some (r,n)) :
    Run p (.act (op fault read write)) s (store s write r n) .next True :=
  .act (show step fault read write s = .ok _ by simp [step,done])

-- A complete match wins before a later duplicate. A truncated tail has
-- no terminator and can never supply a value.
private def image : Bytes := [65,61,88,61,89,0,65,61,90,0,66,61,0,67,61,90]
example : lookup image [65] [] = (3,[]) := rfl
example : lookup image [65] [7,8] = (3,[88,61]) := rfl
example : lookup image [65] [7,8,9,10] = (3,[88,61,89,10]) := rfl
example : lookup image [66] [7] = (0,[7]) := rfl
example : lookup image [67] [7] = (-2,[7]) := rfl
example : lookup [65,66,61,1,0] [65] [7] = (-2,[7]) := rfl
example : lookup image [] [7] = (-22,[7]) := rfl
example : lookup image [65,0] [7] = (-22,[7]) := rfl
example : lookup image [65,61] [7] = (-22,[7]) := rfl

-- A short buffer or a bad observation is untouched, including its length.
private def tiny : Buffer := ⟨[9],3⟩
private def full : Buffer := ⟨[9],4⟩
private def changing : Oracle := fun n => if n = 0 then [([65],[88])] else [([65],[88,89])]
example : capture (changing 0) tiny = (4,tiny) := rfl
example : capture (changing 0) full = (4,⟨[65,61,88,0],4⟩) := rfl
example : capture [] full = (0,⟨[],4⟩) := rfl
example : capture [([65],[]),([66],[0])] full = (-22,full) := rfl
example : capture [([61],[])] full = (-22,full) := rfl
example : run false changing 0 (.vecEnvCopy full) = none := rfl
example : run false changing 0 (.envLookup image [65] []) = some (.looked 3 [],0) := rfl
example : run true changing 0 (.vecEnvCopy tiny) = some (.captured 4 tiny,1) ∧
    run true changing 1 (.vecEnvCopy full) = some (.captured 5 full,2) := ⟨rfl,rfl⟩

-- Neither a successful capture equation nor lookup bytes are post facts.
example (f : Interpretation) : Post f (.vecEnvCopy full) (.captured (-1) ⟨[],0⟩) :=
  ⟨by decide,by decide,by decide⟩
example : Post status (.envLookup image [65] [7]) (.looked 3 [0]) ∧
    Post status (.envLookup image [65] [7]) (.looked 3 [88]) :=
  ⟨⟨by decide,by decide,rfl,rfl⟩,⟨by decide,by decide,rfl,rfl⟩⟩
example : ¬ Post status (.envLookup image [65] [7]) (.looked 1 [88]) :=
  fun h => by have := h.2.2.1; contradiction
example : ¬ Post status (.envLookup image [65] [7]) (.looked 3 []) :=
  fun h => by have := h.2.2.2; contradiction

end Makoto.S1.Environment
