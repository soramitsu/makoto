import CoreVCNativeSHA
import CoreVCNativePackaging

/-! Authenticate the logical release fields with the tagged digest
algorithm. The package checker still replays all arithmetic evidence.
These conclusions make no assumption about digest collisions. -/
namespace Makoto.S1.CoreVC.Native.Identity
open Bridge NativeProof EvidenceReplay Windows Verify Published CoreJson SHA256
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- The definition block used by this declaration-free scalar profile. -/
def definitionBlock : String :=
  "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n"

structure Labels where
  definitions : Octets
  prelude : Octets
  build : Octets

def labels (j : J) : Option Labels := do
  let tc ← field j "toolchain"
  return ⟨← Published.digest j "definitions",← Published.digest tc "prelude",← Published.digest tc "build"⟩

def utf8 (s : String) : Octets := s.toUTF8.data.toList

private def digit (v : Nat) : UInt8 := (if v < 10 then 48+v else 87+v).toUInt8
private def hex (b : UInt8) := [digit (b.toNat/16),digit (b.toNat%16)]

/-- No octet of a multibyte UTF-8 sequence is a JSON escape character.
Escape only controls, quotes and reverse solidus. -/
def escape (b : UInt8) : Octets :=
  match b.toNat with
  | 34 => [92,34] | 92 => [92,92] | 8 => [92,98] | 9 => [92,116]
  | 10 => [92,110] | 12 => [92,102] | 13 => [92,114]
  | n => if n < 32 then [92,117,48,48] ++ hex b else [b]

def quoteBytes (s : String) : Octets := 34 :: ((utf8 s).flatMap escape ++ [34])

private def hashBytes (bs : Octets) : Octets := utf8 "\"sha256:" ++ bs.flatMap hex ++ [34]

def goalPayload (d : Labels) (statement : String) : Octets :=
  utf8 "{\"definitions\":" ++ hashBytes d.definitions ++ utf8 ",\"prelude\":" ++ hashBytes d.prelude ++
    utf8 ",\"rules\":2,\"statement\":" ++ quoteBytes statement ++ [125]

def basePayload (d : Labels) (rows : List Published.Row) : Octets :=
  let goals := rows.map fun r => [91] ++ quoteBytes r.id ++ [44] ++ hashBytes r.goal ++ [93]
  utf8 "{\"definitions\":" ++ hashBytes d.definitions ++ utf8 ",\"goals\":[" ++
    List.intercalate [44] goals ++ utf8 "],\"kernel\":" ++ hashBytes d.build ++
    utf8 ",\"prelude\":" ++ hashBytes d.prelude ++ utf8 ",\"support\":[]}"

def goalIdentity (d : Labels) (g : Goal) : String × Option Octets :=
  (g.id,tagged "goal" (goalPayload d (String.join g.lines)))

def key (bs : Octets) : String := String.join (bs.map fun b => EvidenceWire.byteHex b.toNat)

def named (file : String × Octets) : Bool :=
  (tagged "evidence" file.2).map key == some file.1

/-- Each goal comes from the regenerated ordered statements. The base
uses the same ordered ID/digest pairs. Evidence uses the supplied raw bytes. -/
abbrev Bound (prelude : Octets) (x : Package) (d : Labels) (h : Index) (gs : List Goal) : Prop :=
  tagged "core" x.core = some h.core ∧
  tagged "definitions" (utf8 definitionBlock) = some d.definitions ∧
  tagged "prelude" prelude = some d.prelude ∧
  gs.map (goalIdentity d) = h.rows.map (fun r => (r.id,some r.goal)) ∧
  tagged "base" (basePayload d h.rows) = some h.base ∧
  x.files.all named = true

def observe (x : Package) : Option (Labels × Index × List Goal) := do
  let doc ← Verify.parse 256 x.ofuda
  let h ← Published.decode doc
  let p ← Schema.decode (← Verify.parse 256 x.core)
  let gs ← (Auto.mode p).goals p 32
  return (← labels doc,h,gs)

def matchesAll (prelude : Octets) (x : Package) : Bool :=
  match observe x with
  | none => false
  | some (d,h,gs) => decide (Bound prelude x d h gs)

def check (k : DirectAffineGoal.Kernel) (prelude : Octets) (x : Package) :=
  Published.check k x && matchesAll prelude x

variable {k : DirectAffineGoal.Kernel} {prelude : Octets} {x : Package}

theorem exact_iff (doc : J) (h : Index) (tree : J) (p : Schema.Program) (gs : List Goal)
    (docRead : Verify.parse 256 x.ofuda = some doc) (ledger : Published.decode doc = some h)
    (treeRead : Verify.parse 256 x.core = some tree) (program : Schema.decode tree = some p)
    (regen : (Auto.mode p).goals p 32 = some gs) :
    matchesAll prelude x = true ↔ ∃ d, labels doc = some d ∧ Bound prelude x d h gs := by
  cases seen : labels doc <;> simp [matchesAll,observe,docRead,ledger,treeRead,program,regen,seen]

theorem evidence {d : Labels} {h : Index} {gs : List Goal} (yes : Bound prelude x d h gs)
    {file : String} {raw : Octets} (mem : (file,raw) ∈ x.files) :
    ∃ hash, tagged "evidence" raw = some hash ∧ key hash = file ∧ hash.length = 32 := by
  have eq := (List.all_eq_true.mp yes.2.2.2.2.2) _ mem
  simp only [named,beq_iff_eq] at eq
  cases dig : tagged "evidence" raw with
  | none => simp [dig] at eq
  | some hash =>
    simp [dig] at eq
    exact ⟨hash,rfl,eq,(SHA256.size dig).2⟩

theorem sound (ok : check k prelude x = true) :
    Published.check k x = true ∧
      ∃ doc d h p gs,
        Verify.parse 256 x.ofuda = some doc ∧ labels doc = some d ∧
        CoreBytes.Projected (packBytes x.ofuda) Published.decode h ∧
        CoreBytes.Projected (packBytes x.core) Schema.decode p ∧
        (Auto.mode p).goals p 32 = some gs ∧
        Bound prelude x d h gs ∧ Valid gs ∧ Auto.Correct p := by
  obtain ⟨passed,bound⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨doc,h,tree,p,gs,_,read,parsed,encoded,decoded,regen,_,left,right,_⟩ :=
    Published.check_iff.mp passed
  obtain ⟨d,seen,identities⟩ := (exact_iff doc h tree p gs read parsed encoded decoded regen).mp bound
  have prog : CoreBytes.Projected (packBytes x.core) Schema.decode p := ⟨256,tree,right,decoded⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,same,gen,_,_,_,_,_,valid,exec⟩ := Published.sound passed
  cases (same p).mp prog
  cases Option.some.inj (gen.symm.trans regen)
  exact ⟨passed,doc,d,h,_,_,read,seen,⟨256,doc,left,parsed⟩,prog,regen,identities,valid,exec⟩

theorem total (ok : check k prelude x = true) :
    (∃ p, CoreBytes.Projected (packBytes x.core) Schema.decode p) ∧
      ∀ q, CoreBytes.Projected (packBytes x.core) Schema.decode q → Auto.Correct q :=
  Published.total (sound ok).1

#print axioms exact_iff
#print axioms evidence
#print axioms sound
#print axioms total
end Makoto.S1.CoreVC.Native.Identity
