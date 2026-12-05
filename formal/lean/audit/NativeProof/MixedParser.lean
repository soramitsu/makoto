import audit.NativeProof.MixedScalarRaw

namespace NativeProof.MixedParser
open MixedScalarRaw DirectFormula RawGround

/-- A parsed term carries an equality to the exact input, including names,
carriers, operand order and the spelling of the supported builtin. -/
abbrev Parsed (tag : SortTag) (r : Raw) := {e : MixedScalar.Term tag // raw e = r}

private def logical : (k : Infix) → Option {op : Operator // logic op = k}
  | .and => some ⟨.conj,rfl⟩ | .or => some ⟨.disj,rfl⟩ | .iff => some ⟨.iff,rfl⟩
  | .imp => some ⟨.imp,rfl⟩ | .eq => some ⟨.eq,rfl⟩ | .ne => some ⟨.ne,rfl⟩
  | _ => none

private def comparison : (k : Infix) → Option {op : MixedCompare.Op // cmp op = k}
  | .le => some ⟨.le,rfl⟩ | .ge => some ⟨.ge,rfl⟩ | .lt => some ⟨.lt,rfl⟩
  | .gt => some ⟨.gt,rfl⟩ | .eq => some ⟨.eq,rfl⟩ | .ne => some ⟨.ne,rfl⟩
  | _ => none

private def parseCompare (f : Nat) (k : Infix) (a b : Raw) : Option (Parsed .prop (.infixOp k a b)) := do
  let ⟨op,chosen⟩ ← comparison k
  let ⟨x,hx⟩ ← MixedIntegerRaw.parse f a
  let ⟨y,hy⟩ ← MixedIntegerRaw.parse f b
  return ⟨.input (.comparison op x y), by simp only [raw,chosen,hx,hy]⟩

private def parseLogic (rec : (t : SortTag) → (r : Raw) → Option (Parsed t r))
    (k : Infix) (a b : Raw) : Option (Parsed .prop (.infixOp k a b)) := do
  let ⟨op,chosen⟩ ← logical k
  let ⟨x,hx⟩ ← rec op.input a
  let ⟨y,hy⟩ ← rec op.input b
  return ⟨.binary op x y,by simp only [raw,chosen,hx,hy]⟩

private def parseLet (id : Nat) (t : SortTag) (a b : Raw)
    (rhs : Option (Parsed t a)) (body : Option (Parsed tag b)) :
    Option (Parsed tag (.letE id (tagKind t) a b)) := do
  let ⟨x,hx⟩ ← rhs
  let ⟨y,hy⟩ ← body
  return ⟨.bind id x y,by simp only [raw,hx,hy]⟩

/-- The lexical name table disambiguates Boolean equality of local variables
from integer equality of declared operands. Unsupported syntax and exhausted
fuel have no translation. -/
def parseWith (globals : Names) : Nat → Names → (tag : SortTag) → (input : Raw) → Option (Parsed tag input)
  | 0, _, _, _ => none
  | _+1, ns, tag, .var id => match ns id with
    | some localTag => if localTag = tag then some ⟨.localVar tag id,rfl⟩ else none
    | none => if globals id = some tag then some ⟨.input (.global tag id),rfl⟩ else none
  | _+1, _, .prop, .prop v => some ⟨.literal .prop v,rfl⟩
  | _+1, _, .bool, .bool v => some ⟨.literal .bool v,rfl⟩
  | f+1, ns, .prop, .unary .notP x => do
    let ⟨e,h⟩ ← parseWith globals f ns .prop x
    return ⟨.neg e,by simp only [raw,h]⟩
  | f+1, ns, .bool, .unary .notB x => do
    let ⟨e,h⟩ ← parseWith globals f ns .bool x
    return ⟨.neg e,by simp only [raw,h]⟩
  | f+1, ns, .bool, .app (.const name) [x] =>
    if h : name = "Makoto.toBool" then do
      let ⟨e,hx⟩ ← parseWith globals f ns .prop x
      return ⟨.toBool e,by simp only [raw,h,hx]⟩
    else if h : name = "decide" then do
      let ⟨e,hx⟩ ← parseWith globals f ns .prop x
      return ⟨.decideBool e,by simp only [raw,h,hx]⟩
    else none
  | f+1, ns, .prop, .infixOp k a b =>
    parseLogic (parseWith globals f ns) k a b <|> parseCompare f k a b
  | f+1, ns, tag, .letE id .boolean a b =>
    parseLet id .bool a b (parseWith globals f ns .bool a) (parseWith globals f (define ns id .bool) tag b)
  | f+1, ns, tag, .letE id .proposition a b =>
    parseLet id .prop a b (parseWith globals f ns .prop a) (parseWith globals f (define ns id .prop) tag b)
  | _+1, _, _, _ => none

def parse := parseWith (fun _ => none)

def declaredNames (bound : MixedInteger.Decls) : Names := fun id =>
  match bound id with | some (_,.prop) => some .prop | some (_,.bool) => some .bool | _ => none

/-- The same check that establishes the lexical environment agreement also
rejects references of the wrong carrier in arithmetic operands. -/
def formula (depth : Nat) (bound : MixedInteger.Decls) (r : Raw) :
    Option {e : MixedScalar.Term .prop // raw e = r ∧ admitted depth bound e = true} := do
  let ⟨e,exactInput⟩ ← parseWith (declaredNames bound) depth (fun _ => none) .prop r
  if h : admitted depth bound e then return ⟨e,exactInput,h⟩ else none

end NativeProof.MixedParser
