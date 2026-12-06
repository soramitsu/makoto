import audit.NativeProof.EvidenceWire

namespace NativeProof.ReceiptIdentity
open EvidenceReplay EvidenceWire

/-- Exact UTF-8 domain prefix consumed before the canonical payload. The
hash parameter operates on the complete byte string, including the NUL. -/
def tagged (hash : Bytes → Bytes) (domain : String) (payload : Bytes) : Bytes :=
  hash (("makoto." ++ domain ++ ".v1").toUTF8.data.toList ++ [0] ++ payload)

abbrev Entry := String × String

def goalBytes (prelude definitions : Bytes) (statement : String) : Bytes :=
  (obj [member "definitions" (hashString definitions), member "prelude" (hashString prelude),
        member "rules" "1", member "statement" (quoted statement)]).toUTF8.data.toList

def baseBytes (kernel prelude definitions : Bytes) (entries : List (String × Bytes)) : Bytes :=
  (obj [member "definitions" (hashString definitions),
        member "goals" (array (entries.map fun (name,digest) => array [quoted name,hashString digest])),
        member "kernel" (hashString kernel),member "prelude" (hashString prelude),member "support" "[]"]).toUTF8.data.toList

structure Inventory where
  prelude : Bytes
  definitions : Bytes
  goals : List (String × Bytes)
  base : Bytes

def collect (hash : Bytes → Bytes) (kernel prelude definitions : Bytes) (entries : List Entry) : Inventory :=
  let p := tagged hash "prelude" prelude
  let d := tagged hash "definitions" definitions
  let goals := entries.map fun (name,s) => (name, tagged hash "goal" (goalBytes p d s))
  ⟨p,d,goals,tagged hash "base" (baseBytes kernel p d goals)⟩

def expected (inventory : Inventory) (position : Nat) : Option Expected := do
  let (name,goal) ← inventory.goals[position]?
  return ⟨EvidenceSource.profile,inventory.base,name,goal⟩

theorem original_at (hash : Bytes → Bytes) (kernel prelude definitions : Bytes) (entries : List Entry)
    (position : Nat) (e : Expected)
    (selected : expected (collect hash kernel prelude definitions entries) position = some e) :
    ∃ statement, entries[position]? = some (e.id,statement) ∧
      e.profile = EvidenceSource.profile ∧
      e.goal = tagged hash "goal" (goalBytes (tagged hash "prelude" prelude)
        (tagged hash "definitions" definitions) statement) ∧
      e.base = (collect hash kernel prelude definitions entries).base := by
  cases h : entries[position]? with
  | none => simp [expected,collect,List.getElem?_map,h] at selected
  | some entry =>
    obtain ⟨name,s⟩ := entry
    simp [expected, collect, List.getElem?_map,h] at selected
    subst e
    exact ⟨s,rfl,rfl,rfl,rfl⟩

/-- The ordinary receipt gate binds *every* selector to the statement at
the selected occurrence and the base of the complete ordered inventory. -/
theorem accepted (hash : Bytes → Bytes) (kernel prelude definitions : Bytes) (entries : List Entry)
    (i : Nat) (e : Expected) (selected : expected (collect hash kernel prelude definitions entries) i = some e)
    (read : Bytes → Option Cert) (route : Regenerate G) (invoke : Matrix → Weights → Bool)
    (g : G) (bytes : Bytes) (ok : EvidenceReplay.accept read canonical route invoke e g bytes = some ()) :
    ∃ c s, read bytes = some c ∧ bytes = render c ∧ entries[i]? = some (c.id,s) ∧
      c.goal = tagged hash "goal" (goalBytes (tagged hash "prelude" prelude) (tagged hash "definitions" definitions) s) ∧
      c.base = (collect hash kernel prelude definitions entries).base := by
  obtain ⟨c,_,replayed,wire,_⟩ := serialized read route invoke e g bytes ok
  obtain ⟨s,atPos,_,goal,base⟩ := original_at _ _ _ _ _ _ _ selected
  rw [← replayed.identity] at atPos goal base
  exact ⟨c,s,replayed.decoded,wire,atPos,goal,base⟩

end NativeProof.ReceiptIdentity
