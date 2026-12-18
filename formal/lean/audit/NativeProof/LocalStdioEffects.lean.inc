import LocalSubmissionBytes

/-!
A private regular output stream appends at EOF. Its user-visible sequence
includes bytes still pending in stdio. The ordinary run may drain any
prefix after each write. The readback run drains everything and uses
pread at the previous end. No step inspects another writer, file metadata
changed by a reader, an external alias, or errno. Temporary streams start
empty, and truncation really clears them. Live handle checks are supplied
by the route proof. These are laws for successful calls only.
-/
namespace NativeProof.LocalStdioEffects
open LocalSubmissionRead (route width)
open LocalSubmissionWord (fields)
open LocalSubmissionCanonical (good canonical)
open LocalSubmissionBytes (submitted)
open LocalOutputRoute (Legal paths opcode tag binding opened fixed advance)

structure Stream where
  disk : List Nat
  pending : List Nat
  live : Bool
  writes : Nat
deriving DecidableEq

def initial (d : Nat) : Stream := ⟨[], [], d == 65 || d == 82, 0⟩
def logical (s : Stream) := s.disk ++ s.pending
def flush (s : Stream) := {s with disk := logical s, pending := []}
def close (s : Stream) := {flush s with live := false}
def drain (s : Stream) (k : Nat) :=
  {s with disk := s.disk ++ s.pending.take k, pending := s.pending.drop k}

def write (audit : Bool) (policy : Nat → Nat) (s : Stream) (bs : List Nat) :=
  let next := {s with pending := s.pending ++ bs, writes := s.writes + 1}
  if audit then flush next else drain next (policy s.writes)

-- The writer is at the physical end after a flush. A positional read,
-- even on the same descriptor, does not move that position.
def pread (s : Stream) (offset count : Nat) :=
  (((s.disk.drop offset).take count), s)

def step (audit : Bool) (policy : Nat → Nat) (d : Nat) (s : Stream) (n : Nat) : Stream :=
  if tag (route n) = d then
    if opcode (route n) = 0 then ⟨[], [], true, s.writes⟩
    else if opcode (route n) = 1 then {s with live := true}
    else if opcode (route n) = 2 then write audit policy s (fields n).data
    else close s
  else s

def play (audit : Bool) (policy : Nat → Nat) (d : Nat) (ns : List Nat) :=
  ns.foldl (step audit policy d) (initial d)

private theorem drained (s : Stream) (k : Nat) : flush (drain s k) = flush s := by
  simp [flush, logical, drain, List.append_assoc]

theorem forwarded (policy : Nat → Nat) (s : Stream) (bs : List Nat) :
    flush (write false policy s bs) = write true policy (flush s) bs := by
  simp only [write, Bool.false_eq_true, if_false, if_true, drained]
  simp [flush, logical, List.append_assoc]

private theorem commute (policy : Nat → Nat) (d : Nat) (s : Stream) (n : Nat) :
    flush (step false policy d s n) = step true policy d (flush s) n := by
  unfold step
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · exact forwarded policy s _
        · simp [flush, close, logical]
  · rfl

-- This holds at every prefix, even before a final fflush or fclose.
theorem simulation (policy : Nat → Nat) (d : Nat) (ns : List Nat) :
    flush (play false policy d ns) = play true policy d ns := by
  suffices ∀ s, flush (ns.foldl (step false policy d) s) =
      ns.foldl (step true policy d) (flush s) from this (initial d)
  induction ns with
  | nil => intro s; rfl
  | cons n ns ih =>
    intro s
    rw [List.foldl_cons, List.foldl_cons, ih, commute]

theorem position (policy : Nat → Nat) (s : Stream) (bs : List Nat) :
    let t := write true policy s bs
    t.disk.length = (logical s).length + bs.length ∧ t.pending = [] ∧
    pread t (logical s).length bs.length = (bs, t) := by
  have endBytes : (write true policy s bs).disk = logical s ++ bs := by
    simp [write, flush, logical, List.append_assoc]
  dsimp only
  refine ⟨by rw [endBytes, List.length_append], rfl, ?_⟩
  rw [pread, endBytes, List.drop_left, List.take_length]

-- A never-opened temporary file cannot have a binding or prior bytes.
-- This is what makes truncation safe, even if a descriptor is reused.
private structure Tracks (policy : Nat → Nat) (d : Nat) (ns : List Nat) : Prop where
  disk : (play true policy d ns).disk = submitted d ns
  empty : (play true policy d ns).pending = []
  fresh : d ∈ paths → ¬ opened (ns.map route) d →
    submitted d ns = [] ∧ ∀ h, binding (ns.map route) h ≠ some d

private theorem start (policy : Nat → Nat) (d : Nat) : Tracks policy d [] := by
  refine ⟨rfl, rfl, fun path _ => ⟨rfl, ?_⟩⟩
  intro h
  simp [paths] at path
  rcases path with rfl | rfl | rfl <;> unfold binding fixed <;>
    simp only [List.map_nil, List.foldl_nil] <;> split <;> simp <;> split <;> simp

private theorem append (d : Nat) (ns : List Nat) (n : Nat) :
    submitted d (ns ++ [n]) =
      submitted d ns ++ (if tag (route n) = d then (fields n).data else []) := by
  simp [submitted, LocalSubmissionLines.tag, tag]

private theorem keep {policy : Nat → Nat} {d n : Nat} {ns : List Nat}
    (prior : Tracks policy d ns) (ok : good n = true)
    (legal : Legal (ns.map route) (route n)) : Tracks policy d (ns ++ [n]) := by
  have next : play true policy d (ns ++ [n]) =
      step true policy d (play true policy d ns) n := by simp [play]
  have other : opcode (route n) ≠ 2 → (fields n).data = [] := (canonical ok).2.2
  constructor
  · rw [append, next, step]
    split
    · rename_i hit
      split
      · rename_i first
        rw [Legal, if_pos (by omega)] at legal
        obtain ⟨_, path, mode, _⟩ := legal
        rw [hit] at path mode
        have fresh : ¬ opened (ns.map route) d := fun h => by
          have := mode.mpr (.inr h)
          omega
        rw [other (by omega), (prior.fresh path fresh).1]
        rfl
      · split
        · rename_i app
          simp [other (by omega), prior.disk]
        · split
          · simp [write, flush, logical, prior.empty, prior.disk]
          · rename_i closed
            simp [close, flush, logical, other closed, prior.empty, prior.disk]
    · simp [prior.disk]
  · rw [next, step]
    split
    · split
      · rfl
      · split
        · exact prior.empty
        · split <;> rfl
    · exact prior.empty
  · intro path fresh
    simp only [List.map_append, List.map_cons, List.map_nil] at fresh ⊢
    have old : ¬ opened (ns.map route) d := by
      rintro ⟨x, hx, a, b⟩
      exact fresh ⟨x, List.mem_append_left _ hx, a, b⟩
    obtain ⟨nil, free⟩ := prior.fresh path old
    have miss : tag (route n) ≠ d := by
      intro eq
      by_cases opening : opcode (route n) < 2
      · exact fresh ⟨route n, by simp, opening, eq⟩
      · rw [Legal, if_neg opening] at legal
        exact free _ (legal.1.trans (congrArg some eq))
    rw [append, if_neg miss, nil]
    refine ⟨rfl, ?_⟩
    intro h
    rw [binding, List.foldl_append]
    change advance h (binding (ns.map route) h) (route n) ≠ some d
    unfold advance
    split
    · split
      · exact fun eq => miss (Option.some.inj eq)
      · exact free h
    · split
      · exact free h
      · split
        · simp
        · exact free h

private theorem tracked {calls : List Nat}
    (routes : LocalOutputRoute.Verified (calls.map route))
    (valid : calls.all good = true) (policy : Nat → Nat) (d : Nat) :
    Tracks policy d calls := by
  suffices ∀ pre rest : List Nat, calls = pre ++ rest → Tracks policy d pre →
      Tracks policy d calls from this [] calls rfl (start _ _)
  intro pre rest
  induction rest generalizing pre with
  | nil =>
    intro eq done
    rw [eq, List.append_nil]
    exact done
  | cons n ns ih =>
    intro eq prior
    refine ih (pre ++ [n]) (by simp [eq]) (keep prior ?_ ?_)
    · exact List.all_eq_true.mp valid n (by rw [eq]; simp)
    · exact routes.legal _ _ (ns.map route) (by rw [eq, List.map_append, List.map_cons])

theorem preserved {calls hooks js : List Nat} {f : LocalProcess.Files} {r : LocalProcess.Run}
    (seen : LocalSubmission.Verified calls hooks js f r) (valid : calls.all good = true)
    (d : Nat) (hd : d ∈ [65,80,82,84,76]) (policy : Nat → Nat) :
    (close (play false policy d calls)).disk = LocalWire.bytes (LocalOutputBuffer.file d f) ∧
    (play true policy d calls).disk = LocalWire.bytes (LocalOutputBuffer.file d f) := by
  have bytes := LocalSubmissionBytes.delivered seen valid d hd
  rw [seen.agreement] at bytes
  have exactDisk := (tracked seen.routes valid policy d).disk.trans bytes
  exact ⟨(congrArg Stream.disk (simulation policy d calls)).trans exactDisk, exactDisk⟩

theorem readAt {pre post hooks js : List Nat} {n : Nat} {f : LocalProcess.Files}
    {r : LocalProcess.Run} (seen : LocalSubmission.Verified (pre ++ n :: post) hooks js f r)
    (valid : (pre ++ n :: post).all good = true) (writing : opcode (route n) = 2)
    (policy : Nat → Nat) :
    let d := tag (route n)
    let before := play true policy d pre
    let after := play true policy d (pre ++ [n])
    hooks[pre.length]? = some n ∧ after.disk.length = (logical before).length + width n ∧
    pread after (logical before).length (width n) = ((fields n).data, after) := by
  obtain ⟨fit, packed, _⟩ := canonical (List.all_eq_true.mp valid n (by simp))
  have size := (LocalSubmissionWord.recover fit).2.1
  rw [packed] at size
  dsimp only
  have next : play true policy (tag (route n)) (pre ++ [n]) =
      write true policy (play true policy (tag (route n)) pre) (fields n).data := by
    simp only [play, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [step, writing]
  rw [size, next]
  have got := position policy (play true policy (tag (route n)) pre) (fields n).data
  exact ⟨(LocalSubmission.writeAt seen writing).1, got.1, got.2.2⟩

theorem controls :
    let s := initial 65
    let plain := write false (fun _ => 1) s [65,0,10]
    let audit := write true (fun _ => 1) s [65,0,10]
    plain.disk ≠ audit.disk ∧ plain.pending = [0,10] ∧
    close plain = close audit ∧ (close plain).live = false ∧
    (pread audit 1 3).1 ≠ [65,0,10] ∧
    (pread plain 0 3).1 ≠ [65,0,10] ∧
    (step true (fun _ => 0) 80 (close audit) 320).disk = [] ∧
    (step true (fun _ => 0) 80 (close audit) 321).disk = [65,0,10] := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``forwarded
  checkNativeProofAxioms ``simulation
  checkNativeProofAxioms ``position
  checkNativeProofAxioms ``preserved
  checkNativeProofAxioms ``readAt
  checkNativeProofAxioms ``controls

end NativeProof.LocalStdioEffects
