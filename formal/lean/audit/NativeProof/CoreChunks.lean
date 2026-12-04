import audit.NativeProof.CoreDecode

/-! A bounded reduction schedule for checking large captured byte strings.
Each leaf is independently parsed canonical JSON. A group contains the
original opening and closing tokens, and a prefix/suffix for every child.
For an object these prefixes contain the original quoted keys and colons.
Only well-delimited containers with unique keys can produce a tree. -/
namespace NativeProof.CoreChunks
open CoreJson

inductive Bytes where
  | atom (raw : String)
  | group (openToken closeToken : String) (items : List (String × Bytes × String))

/-- Decode the actual object key token; the final colon belongs to its
source fragment. The interior must be a single valid JSON string. -/
def key (raw : String) : Option String := do
  let quote::chars := raw.toList | none
  guard (quote=='"')
  let (name,[colon]) ← CoreJson.stringBody chars [] | none
  guard (colon==':')
  return name

mutual
  def parse (b : Bytes) : Option J :=
    match b with
    | .atom s => CoreJson.parse s
    | .group first last entries =>
      if first=="[" && last=="]" then (array entries).map J.arr
      else if first=="{" && last=="}" then (object entries).map J.obj
      else none
  termination_by structural b

  def array (entries : List (String × Bytes × String)) : Option (List J) :=
    match entries with
    | [] => some []
    | (prefix',b,suffix)::rest => do
      guard (prefix'=="" && suffix==(if rest.isEmpty then "" else ","))
      let value ← parse b
      return value :: (← array rest)
  termination_by structural entries

  def object (entries : List (String × Bytes × String)) : Option (List (String × J)) :=
    match entries with
    | [] => some []
    | (prefix',b,suffix)::rest => do
      let name ← key prefix'
      guard (suffix==(if rest.isEmpty then "" else ","))
      let value ← parse b
      let others ← object rest
      guard (!others.any (fun f => f.1==name))
      return (name,value)::others
  termination_by structural entries
end

/- Return the original byte fragments in input order, including separators.
Qualification compares the compiled audit's output byte-for-byte with the
canonical file from the independent frontend run. -/
mutual
  def emit (b : Bytes) (tail : List String) : List String :=
    match b with
    | .atom raw => raw :: tail
    | .group first last entries => first :: emitEntries entries (last :: tail)
  termination_by structural b

  def emitEntries (entries : List (String × Bytes × String)) (tail : List String) : List String :=
    match entries with
    | [] => tail
    | (k,v,sep)::rest => k :: emit v (sep :: emitEntries rest tail)
  termination_by structural entries
end

def original (b : Bytes) : String := String.join (emit b [])

def decode (b : Bytes) := parse b >>= CoreDecode.table

theorem controls :
    (parse (.group "{" "}" [("\"x\":",.atom "[1]","")])).isSome ∧
    (parse (.group "{" "}" [("\"x\",",.atom "[1]","")])).isNone ∧
    (parse (.group "{" "]" [])).isNone ∧
    (parse (.group "[" "]" [("",.atom "true",",")])).isNone := by decide +kernel

end NativeProof.CoreChunks
