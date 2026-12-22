import CarryBody

/-! Each row is one nonempty line split at identifiers and selected
literals. Concatenating its strings recovers the entire trimmed line.
No instruction or helper name is supplied by a trace. -/
namespace NiuePay.CarryBody
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

abbrev Row := List String
abbrev Rows := List Row

namespace Source
abbrev Env := List (String × Expr)

def cast (op : String) (operand : Expr) : Option Expr :=
  match op with
  | "UInt" => some (.uint operand)
  | "SInt" => some (.sint operand)
  | _ => none

def bit : String → Option Expr
  | "0b0" => some (.bit 0)
  | "0b1" => some (.bit 1)
  | _ => none

def binding (s : Env) : Row → Option (String × Expr)
  | ["let '",d," = ",f,"(",x,") + ",g,"(",y,") + ",h,"(",z,");"] => do
      let a ← cast f (← s.lookup x)
      let b ← cast g (← s.lookup y)
      let ci ← cast h (← s.lookup z)
      return (d,.add (.add a b) ci)
  | ["let ",d," : bits('N) = ",i,"['N - 1 .. 0];"] => do
      -- integer_subrange(i, hi, lo), after the prelude check below.
      let hi := Expr.sub .width (.lit 1)
      let lo := Expr.lit 0
      return (d,.getSlice (.add (.sub hi lo) (.lit 1)) (← s.lookup i) lo)
  | ["let ",d," : bits(1) = [",a,"['N - 1]];"] => do
      return (d,.access (← s.lookup a) (.sub .width (.lit 1)))
  | ["let ",d," : bits(1) = if IsZero(",a,") then ",t," else ",f,";"] => do
      let val ← s.lookup a
      return (d,.choose (.eq val (.zeros (.len val))) (← bit t) (← bit f))
  | ["let ",d," : bits(1) = if ",op,"(",x,") == ",b," then ",t," else ",f,";"] => do
      let a ← cast op (← s.lookup x)
      return (d,.choose (.eq a (← s.lookup b)) (← bit t) (← bit f))
  | _ => none

def step (s : Env) (r : Row) : Option Env := do
  let (d,value) ← binding s r
  guard (s.lookup d).isNone
  return (d,value)::s

def read (helpers : Rows) (rows : Rows) : Option Result := do
  guard (helpers == [
    ["function IsZero(","x",") = (","x"," == sail_zeros('","n","))"],
    ["function integer_subrange(","i",", ","hi",", ","lo",") = get_slice_int(",
      "hi"," - ","lo"," + 1, ","i",", ","lo",")"]])
  let ["val AddWithCarry : forall 'N, 'N > 0."] ::
      ["(bits('N), bits('N), bits(1)) -> (bits('N), bits(4))"] ::
      ["function AddWithCarry (",a,", ",b,", ",ci,") = {"] :: body := rows | none
  guard (a != b && a != ci && b != ci)
  let [r,["}"]] := body.drop 7 | none
  let ["return((",v,", ((",n," @ ",z,") @ ",c,") @ ",o,"))"] := r | none
  let s ← (body.take 7).foldlM step [(a,.x),(b,.y),(ci,.carry)]
  let nz := Expr.append (← s.lookup n) (← s.lookup z)
  return (← s.lookup v,.append (.append nz (← s.lookup c)) (← s.lookup o))

end Source
end NiuePay.CarryBody
