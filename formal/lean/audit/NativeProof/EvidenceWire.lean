import audit.NativeProof.EvidenceReplay

namespace NativeProof.EvidenceWire
open EvidenceReplay EvidenceSource

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)
def byteHex (n : Nat) := String.ofList [hexDigit (n/16), hexDigit (n%16)]
def escape (c : Char) : String :=
  match c.toNat with
  | 34 => "\\\"" | 92 => "\\\\" | 8 => "\\b" | 9 => "\\t" | 10 => "\\n" | 12 => "\\f" | 13 => "\\r"
  | n => if n < 32 then "\\u00" ++ byteHex n else String.singleton c

def quoted (s : String) := "\"" ++ String.join (s.toList.map escape) ++ "\""
def array (v : List String) := "[" ++ ",".intercalate v ++ "]"
def member (k v : String) := quoted k ++ ":" ++ v
def obj (v : List String) := "{" ++ ",".intercalate v ++ "}"
def hashString (bs : Bytes) := quoted ("sha256:" ++ String.join (bs.map (fun b => byteHex b.toNat)))
def optional (k : String) (f : α → String) (xs : List α) :=
  if xs.isEmpty then [] else [member k (array (xs.map f))]

def stepJSON (s : Step) : String :=
  let (name,arg) := stepEncoding s
  match arg with
  | none => quoted name
  | some (.text t) => obj [member name (quoted t)]
  | some (.num z) => obj [member name (toString z)]
  | some (.pair a b) => obj [member name (array [toString a,toString b])]

/-- Object keys are in the byte order selected by makoto-base. Optional empty
arrays are absent; externally tagged enum payloads keep their signed widths. -/
def render (c : Cert) : Bytes := (obj (
  [member "base" (hashString c.base)] ++
  optional "components" (fun s => quoted (selectorName s)) c.parts ++
  optional "cuts" (fun n => toString n.toNat) c.cuts ++
  [member "goal" (hashString c.goal),member "id" (quoted c.id)] ++
  (if c.prepared then [member "prepared" "true"] else []) ++ [member "profile" (quoted c.profile)] ++
  optional "steps" stepJSON c.steps ++
  [member "translation" (quoted (selectorName c.translation)),
   member "weights" (array (c.weights.map (fun row => array (row.map (fun n => toString n.toNat)))))])).toUTF8.toList

def canonical (c : Cert) : Option Bytes := do
  guard (c.weights.all (fun row => row.all (fun w => w.toNat < 2^63)))
  let bytes := render c
  guard (bytes.length ≤ byteLimit)
  return bytes

/-- Any candidate returned by any decoder must reconstruct the original
bytes before it can pass the checked replay. In particular every accepted
multiplier, even one the kernel would later omit, fits nonnegative i64. -/
theorem serialized (read : Bytes → Option Cert) (R : Regenerate G) (kernel : Matrix → Weights → Bool)
    (e : Expected) (g : G) (bytes : Bytes) (ok : accept read canonical R kernel e g bytes = some ()) :
    ∃ c bs, Accepted read canonical R kernel e g bytes c bs ∧ bytes = render c ∧
      ∀ wts ∈ c.weights, ∀ w ∈ wts, w.toNat < 2^63 := by
  obtain ⟨c,bs,h⟩ := accepted _ _ _ _ _ _ _ ok
  have canon := h.canonical
  simp only [canonical,bind,Option.bind_eq_some_iff] at canon
  obtain ⟨_,valid,_,_,enc⟩ := canon
  simp [guard] at valid
  exact ⟨c,bs,h,(Option.some.inj enc).symm,valid⟩

open CoreExec HostMatrixSource in
theorem core_branches (read : Bytes → Option Cert) (R : Regenerate G) (kernel : Matrix → Weights → Bool)
    (e : Expected) (g : G) (bytes : Bytes) (ok : accept read canonical R kernel e g bytes = some ())
    (p : Nat → Option Fn) (id aid pid gid : Nat)
    (entry : p id=some (Matrix.compiled aid pid gid)) (adder : p aid=some Addition.compiled)
    (product : p pid=some (Product.compiled aid)) (cmp : p gid=some Comparison.compiled)
    (invoke : ∀ b w, kernel b w = true → ∃ data chosen cols fuel,
      build b w = .invoke data chosen cols ∧
      observe p fuel id [.words data,.words chosen,.word cols] none=some (.flag true,none)) :
    ∃ c bs, Accepted read canonical R kernel e g bytes c bs ∧ ∀ b ∈ bs,
      ∀ xs : List Int, (∀ row ∈ b, row.length=xs.length+1) →
      ¬ (∀ row ∈ b, 0 ≤ value (HostMatrix.sourceRow row) xs) := by
  apply refutes_all _ _ _ _ _ _ _ ok
  intro b w success xs width
  obtain ⟨data,chosen,cols,fuel,call,checked⟩ := invoke b w success
  obtain ⟨_,_,_,rect,_,_⟩ := HostMatrix.dispatch _ _ call
  cases b with
  | nil => cases call
  | cons row rest =>
    have right := rect row (by simp)
    have left := width row (by simp)
    exact HostMatrix.signed p id aid pid gid fuel entry adder product cmp _ w data chosen cols call xs
      (left.symm.trans right) checked

end NativeProof.EvidenceWire
