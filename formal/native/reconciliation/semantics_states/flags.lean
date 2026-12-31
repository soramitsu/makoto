import SemanticsFlagInstance
import SemanticsFlagResult
open NiuePay
open SemanticsFlagMachine SemanticsFlagMemory SemanticsFlagHeap SemanticsFlagInstance SemanticsFlagRuns SemanticsFlagResult
open SemanticsFlagImage
open SemanticsMachine (Ty join fetch)
open SemanticsPending (Heap)
def names : Array String := #["zdecode_cfinv_aarch64_instrs_integer_flags_cfinv","zdecode_axflag_aarch64_instrs_integer_flags_axflag","zdecode_xaflag_aarch64_instrs_integer_flags_xaflag","zdecode_aarch32_instrs_SETPAN_A1enc_A_txt","zdecode_aarch32_instrs_SETPAN_T1enc_A_txt"]
def machine (xs : Array String) : Machine :=
  let n := fun i => (xs.getD i "0").toNat!
  let bits := (xs.getD 18 "").toUTF8
  { regs := { c := .ofNat 1 (n 4), z := .ofNat 1 (n 5), v := .ofNat 1 (n 6), n := .ofNat 1 (n 7), el := .ofNat 2 (n 8),
              pan := .ofNat 1 (n 9), event := .ofNat 1 (n 10), cond := .ofNat 4 (n 11) }
    it := .ofNat 8 (n 12), thumb := .ofNat 1 (n 13), nrw := .ofNat 1 (n 14), pending := .ofNat 8 (n 15)
    tag := Fin.ofNat 8 (n 16), scratch := (xs.getD 17 "0").toInt!, feature := fun i => bits.get! i == 49 }

/-! Named blocks -/
def word (s : Blocks) (t : Ty) (r : Ref) : String :=
  match s.get (.int t) r with
  | .ok (.word w) => toString w.toNat
  | _ => "-"
def named (s : Blocks) (r : Ref) : String :=
  match s.get .ptr r with
  | .ok (.ref r) =>
    match s.at r.loc with
    | none => "freed"
    | some b => if b.kept then "old" else
      match s.strlen r with
      | .ok n => String.ofList ((List.range n).map fun i => match b.find (r.off+i) with
        | some ⟨_,_,.word w⟩ => Char.ofNat w.toNat
        | _ => '?')
      | _ => "open"
  | _ => "-"
def shown (v : String) (s : Blocks) : String :=
  let tag := word s .i32 ⟨.glob 26,0⟩
  let big := match s.get .mpz ⟨.glob 19,0⟩ with
    | .ok (.big z) => toString z
    | _ => "-"
  " ".intercalate ([v]++((List.range 9)++[18,21,22]).map (fun k => word s .i64 ⟨.glob k,0⟩)++
    [word s .i8 ⟨.glob 10,0⟩,tag,if tag == "2" || tag == "5" then named s ⟨.glob 26,8⟩ else word s .i32 ⟨.glob 26,8⟩,
     named s ⟨.glob 27,0⟩,big])

/-! Bytes with the one-limb GMP -/
def number (h : Heap) (a n : Nat) : Nat := match fetch h a n with
  | some bs => join bs
  | none => 0
def cstring (h : Heap) (a : Nat) : Nat → List Char
  | 0 => []
  | n+1 => match h a with
    | some b => if b = 0 then [] else Char.ofNat b.toNat :: cstring h (a+1) n
    | none => ['?']
def bytes (v : String) (h : Heap) : String :=
  let tag := number h (samplePlace 26) 4
  let size := number h (samplePlace 19 + 4) 4
  let limb := toString (number h (number h (samplePlace 19 + 8) 8) 8)
  let owned := number h (samplePlace 26 + 8) (if tag = 2 ∨ tag = 5 then 8 else 4)
  let place := number h (samplePlace 27) 8
  " ".intercalate ([v]++((List.range 9)++[18,21,22]).map (fun k => toString (number h (samplePlace k) 8))++
    [toString (number h (samplePlace 10) 1),toString tag,
     if owned = 14400 then (if tag = 2 ∨ tag = 5 then "old" else "-") else toString owned,
     if place = 14336 then "old" else String.ofList (cstring h place 64),
     if size = 0 then "0" else if size < 2^31 then limb else "-"++limb])

def result {σ P : Type} (show_ : String → σ → String) :
    SemanticsMachine.Res (Option (SemanticsMachine.Val P) × σ) → String
  | .ok (some (.int v),s) => show_ (toString v.toNat) s
  | .ok _ => "other"
  | .error .aborted => "aborted"
  | .error e => reprStr e
def step (line : String) : String :=
  let xs := (line.splitOn " ").toArray
  let m := machine xs
  let name := names[(xs.getD 0 "").toNat!]!
  let x := BitVec.ofNat 64 (xs.getD 1 "").toNat!
  let known := xs.getD 3 "" == "1"
  if xs.getD 2 "" == "0" then result shown (Run known name x (initial m ⟨⟨0,10⟩,⟨0,12⟩⟩))
  else
    -- `sampleHeap m` as a table, for speed.
    let table := (sampleWrites m).foldl (fun t w => (w.2.foldl (fun (t,a) b => (t.set! a (some b),a+1)) (t,w.1)).1)
      (Array.replicate 32768 (some (0 : UInt8)))
    let h : Heap := fun a => if a < 32768 then table[a]! else some 0
    result (fun v (s : State) => bytes v s.heap) (Compiled (sampleSpace m known) small name x h m sampleStrings)
partial def loop (i o : IO.FS.Stream) : IO Unit := do
  let s ← i.getLine
  if s.isEmpty then return
  o.putStrLn (step s.trimAscii.toString)
  loop i o
def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
