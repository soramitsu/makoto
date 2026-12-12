import WriteTrace

namespace Windows

-- Stop at the next WriteFile request or a real ExitProcess. A writer
-- certificate admits only the two other imports used on these paths.
def seekWrite (p : Image) (s : State) : Nat → Option Result
  | 0 => none
  | n+1 =>
    if s.pc = .api .writeFile then some (.inr s)
    else if (match s.pc with
      | .image _ | .api .getStdHandle | .api .exitProcess => true
      | _ => false) then
      match step p s with
      | some (.inl o) => some (.inl o)
      | some (.inr t) => seekWrite p t n
      | none => none
    else none

structure WriteFrame where
  state : State
  pending : List (List Nat)
  deriving DecidableEq

def Write.count : Write → Nat
  | .failure => 0
  | .limit k => k

-- A failed or stalled fwrite drops the rest of its current chunk.
-- A short successful write retries the suffix of the same chunk.
def remainingWrites (row : List Nat) (rest : List (List Nat)) (w : Write) :=
  if 0 < w.count ∧ w.count < row.length then row.drop w.count :: rest else rest

def writeResponses (n : Nat) := Write.failure :: (List.range (n+1)).map Write.limit

def writeEdge (p : Image) (s : State) (row : List Nat) (rest : List (List Nat))
    (w : Write) : Option WriteFrame :=
  match external {p with scenario := writeCfg w} s .writeFile with
  | some (.inr t) =>
    if t.out = row.take w.count ∧ t.err = [] ∧ t.writeCalls = 1 then
      some ⟨{t with out := [], writeCalls := 0}, remainingWrites row rest w⟩
    else none
  | _ => none

def writeNext (p : Image) (f : WriteFrame) : Option (List WriteFrame) :=
  match seekWrite p f.state 4096, f.pending with
  | some (.inl o), [] => if o = ⟨[], 0, [], []⟩ then some [] else none
  | some (.inr t), row :: rest =>
    if t.pc = .api .writeFile ∧ t.out = [] ∧ t.err = [] ∧ t.writeCalls = 0 ∧
        writeSize p t = some row.length ∧ 0 < row.length ∧ row.length ≤ 4096 then
      (writeResponses row.length).mapM (writeEdge p t row rest)
    else none
  | _, _ => none

def frameOk (p : Image) (frames : List WriteFrame) (f : WriteFrame) : Bool :=
  (writeNext p f).any fun children => children.all fun child => decide (child ∈ frames)

-- Replay small batches against the entire table, so the kernel can
-- release reduction caches between proofs. The join checks that all
-- members of the original table were covered.
def framePart (file : Option Image) (frames part : List WriteFrame) : Bool :=
  file.any fun p => part.all (frameOk p frames)

def graphRoot (file : Option Image) (rows : List (List Nat)) (frames : List WriteFrame) : Bool :=
  file.any fun p => decide (WriteFrame.mk (initial p) rows ∈ frames)

def graphOk (file : Option Image) (rows : List (List Nat)) (frames : List WriteFrame) : Bool :=
  graphRoot file rows frames && framePart file frames frames

theorem joinParts {file : Option Image} {frames left right : List WriteFrame}
    (l : framePart file frames left = true) (r : framePart file frames right = true) :
    framePart file frames (left ++ right) = true := by
  cases file with
  | none => contradiction
  | some p =>
    simp only [framePart, Option.any_some, List.all_append, Bool.and_eq_true] at *
    exact ⟨l, r⟩

end Windows
