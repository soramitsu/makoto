import audit.NativeProof.RecursiveSchemasSource
import audit.NativeProof.DescentWalk

/-! A model of the countdown term walk (`walk` in
`toolchain/obligations/ob_schemas.mkt`) over the term language below,
including equality of values by their address, scoped guard facts, strict lets, quantifier and
pattern scopes, and the call check for the scalar, quotient, interval and
list-prefix measures. `recursive_schemas.sh` matches the Makoto text against
the templates this model follows and generates the decision constants in
`RecursiveSchemasSource`. The rest of production admission (`assess`) is not
modelled here.

Terms are grouped exactly as `walk` and `children` treat them: `cond` stands
for `Ite`, `CIte`, `Dite` and `CDite` (the last two bind a proof witness),
`opaque1` for `BNot`, `Neg` and `Proj`, `opaque2` for `StructUpdate`,
`opaqueN` for `ListLit` and `StructLit`, `quant` for `Forall` and `Exists`,
and `leaf` for the remaining constructors without children. Carriers,
spellings, Bool and Prop literals, quantifier kinds and field and pattern
identities do not influence the walk's verdict and are omitted. A source
evaluation needs them, so the semantics stated over these terms is a semantics
of the erased language. -/
namespace NativeProof.RecursiveSchemas
open Descent

structure Name where
  module : String
  name : String
  deriving DecidableEq

inductive Op | add | sub | mul | div | mod | eq | ne | lt | le | gt | ge | and | or | imp | iff
  deriving DecidableEq

mutual
inductive Term where
  | var (id : Nat)
  | int (n : Int)
  | leaf
  | const (c : String)
  | specFn (n : Name)
  | hole
  | app (head : Term) (args : Terms)
  | infixE (op : Op) (a b : Term)
  | not (a : Term)
  | opaque1 (a : Term)
  | opaque2 (a b : Term)
  | opaqueN (xs : Terms)
  | quant (b : Nat) (body : Term)
  | letE (b : Nat) (rhs body : Term)
  | cond (w : Option Nat) (c a b : Term)
  | matchE (s : Term) (arms : Arms)
inductive Terms where
  | nil
  | cons (t : Term) (ts : Terms)
inductive Arms where
  | nil
  | cons (binder : Option Nat) (t : Term) (rest : Arms)
end

/-- The values of the walk. The checker writes a value as a term whose operands are
values, and `unknown` as a variable that no term has. Here a value is the index of its
symbol. Two values are the same address exactly when they are the same index. -/
inductive Sym where
  | unknown
  | var (id : Nat)
  | int (n : Int)
  | bin (op : Op) (a b : Nat)
  | not (a : Nat)
  | len (a : Nat)
  | get (a i : Nat)
  | prefixS (s a b : Nat)
  | call (n : Name) (args : List Nat)
  deriving DecidableEq

def Sym.children : Sym → List Nat
  | .bin _ a b => [a, b]
  | .not a => [a]
  | .len a => [a]
  | .get a i => [a, i]
  | .prefixS s a b => [s, a, b]
  | .call _ ks => ks
  | _ => []

inductive Measure
  | scalar (i : Nat)
  | interval (high low : Nat)
  | length (i : Nat)

/-- The fields of `Descent` that never change during one walk. -/
structure Ctx where
  own : Name
  measure : Measure
  params : List Nat

structure State where
  nodes : List Sym
  env : Nat → Option Nat
  facts : List IndexedFact
  left : Nat
  calls : Nat

def bindKey (env : Nat → Option Nat) (id : Nat) (k : Option Nat) : Nat → Option Nat :=
  fun i => if i = id then k else env i

/-- The first index holding a symbol. Each non-unknown symbol is pushed at most
once, so this stands for the address that the table of terms returns. -/
def find (sym : Sym) : List Sym → Option Nat
  | [] => none
  | x :: xs => if x = sym then some 0 else (find sym xs).map (· + 1)

def intern (st : State) (sym : Sym) : Nat × State :=
  let fresh := (st.nodes.length, {st with nodes := st.nodes ++ [sym]})
  if internsUnknown || sym != .unknown then
    match find sym st.nodes with
    | some i => (i, st)
    | none => fresh
  else fresh

def visit (st : State) (d : Nat) : Option State :=
  if maxDepth < d ∨ st.left = 0 then none else some {st with left := st.left - 1}

def relation : Op → Option Relation
  | .le => some .le
  | .lt => some .lt
  | .ge => some .ge
  | .gt => some .gt
  | .eq => some .equal
  | .ne => some .unequal
  | _ => none

def fact (rel : Relation) (truth : Bool) (a b : Nat) : IndexedFact :=
  let (r, swap) := normalize rel truth
  if swap then ⟨r, b, a⟩ else ⟨r, a, b⟩

/-- `assume_value`. The fuel `maxDepth + 1 - d` is exactly the number of
depths `spend` still admits, so the recursion is structural without
changing which inputs are accepted. -/
def assumeF : Nat → State → Nat → Bool → Nat → Option State
  | 0, _, _, _, _ => none
  | fuel + 1, st0, k, truth, d =>
    if maxDepth < d ∨ st0.left = 0 then none else
    let st : State := {st0 with left := st0.left - 1}
    match st.nodes[k]? with
    | some (.not a) => assumeF fuel st a (!truth) (d + 1)
    | some (.bin op a b) =>
      if op = .and ∧ truth = true then
        match assumeF fuel st a true (d + 1) with
        | none => none
        | some st => assumeF fuel st b true (d + 1)
      else
        match relation op with
        | none => some st
        | some rel =>
          if maxFacts ≤ st.facts.length then none
          else some {st with facts := st.facts ++ [fact rel truth a b]}
    | _ => some st

def assume (st : State) (k : Nat) (truth : Bool) (d : Nat) : Option State :=
  assumeF (maxDepth + 1 - d) st k truth d

def tableOf (nodes : List Sym) (facts : List IndexedFact) : Table where
  number k := match nodes[k]? with
    | some (.int n) => some n
    | _ => none
  isLength k := match nodes[k]? with
    | some (.len _) => true
    | _ => false
  step k := match nodes[k]? with
    | some (.bin .add l d) => some ⟨.add, l, d⟩
    | some (.bin .sub l d) => some ⟨.sub, l, d⟩
    | _ => none
  div k := match nodes[k]? with
    | some (.bin .div a b) => some (a, b)
    | _ => none
  slice k := match nodes[k]? with
    | some (.prefixS s a b) => some ⟨s, a, b⟩
    | _ => none
  lenKey _ := 0
  subKey _ _ := 0
  facts := facts

abbrev State.table (st : State) : Table := tableOf st.nodes st.facts

/-- `moved`, including the limit error after `moveLimit` nodes. -/
def movedR (t : Table) (op : Direction) (old : Nat) : Nat → Nat → Bool → Option Bool
  | 0, _, _ => none
  | fuel + 1, new, strict =>
    if new = old then some strict else
    match t.step new with
    | none => some false
    | some s =>
      if s.op = op ∧ t.bound s.delta 0 = true then
        movedR t op old fuel s.left (strict || t.bound s.delta 1)
      else some false

/-- `descends` for one reached self call with argument keys `ks`. -/
def descent (c : Ctx) (st : State) (ks : List Nat) : Option State :=
  if ks.length ≠ c.params.length then none else
  match c.measure with
  | .scalar i =>
    match c.params[i]?, ks[i]? with
    | some m, some a =>
      match st.nodes[a]? with
      | some (.bin .div n d) =>
        if n ≠ m ∨ (st.table.number d).any (fun v => decide (minDivisor ≤ v)) = false then none
        else if st.table.bound m minDividend then some st else none
      | node =>
        let decrement := match node with
          | some (.bin .sub x e) => decide (x = m) && (st.table.number e).any (fun v => decide (0 < v))
          | _ => false
        if decrement then (if st.table.bound m minDecrementBase then some st else none) else none
    | _, _ => none
  | .interval high low =>
    match c.params[high]?, c.params[low]?, ks[high]?, ks[low]? with
    | some hi, some lo, some nh, some nl =>
      let finish : Option State :=
        let (m, st') := intern st (.bin .sub hi lo)
        if ordered lo hi st'.facts || st'.table.bound m 0 then some st' else none
      match (if nl = lo then movedR st.table .sub hi moveLimit nh false else some false) with
      | none => none
      | some true => finish
      | some false =>
        match (if nh = hi then movedR st.table .add lo moveLimit nl false else some false) with
        | some true => finish
        | _ => none
    | _, _, _, _ => none
  | .length i =>
    match c.params[i]?, ks[i]? with
    | some s, some a =>
      match st.nodes[a]? with
      | some (.prefixS base start stop) =>
        let (len, st') := intern st (.len s)
        if base ≠ s ∨ st'.table.number start ≠ some 0 then none else
        match movedR st'.table .sub len moveLimit stop false with
        | some true => if st'.table.bound len minPrefixLength then some st' else none
        | _ => none
      | _ => none
    | _, _ => none

def inI128 (n : Int) : Bool := decide (-2 ^ 127 ≤ n ∧ n ≤ 2 ^ 127 - 1)

def builtin (s : String) : List Nat → Option Sym
  | [a] => if s = "Makoto.Seq.len" then some (.len a) else none
  | [a, i] => if s = "Makoto.Seq.get" then some (.get a i) else none
  | [a, x, y] =>
    if s = "Makoto.Seq.subrange" then some (if prefixSwap then .prefixS a y x else .prefixS a x y)
    else none
  | _ => none

def headBuiltin (head : Term) (ks : List Nat) : Option Sym :=
  match head with
  | .const s => builtin s ks
  | _ => none

def infixSym (op : Op) (l r : Nat) : Sym := if infixSwap then .bin op r l else .bin op l r

mutual
/-- `walk`. The depth argument is its `depth`. -/
def walk (c : Ctx) : Term → Nat → State → Option (Nat × State)
  | t, d, st0 =>
    match visit st0 d with
    | none => none
    | some st =>
    match t with
    | .var id =>
      match st.env id with
      | some k => some (k, st)
      | none => some (intern st (.var id))
    | .int n => some (intern st (if inI128 n then .int n else .unknown))
    | .leaf => some (intern st .unknown)
    | .const _ => some (intern st .unknown)
    | .specFn n => if bareSelfRejected ∧ n = c.own then none else some (intern st .unknown)
    | .hole => none
    | .not a =>
      match walk c a (d + 1) st with
      | none => none
      | some (k, st) => some (intern st (.not k))
    | .infixE op a b =>
      match walk c a (d + 1) st with
      | none => none
      | some (l, st) =>
        match walk c b (d + 1) st with
        | none => none
        | some (r, st) => some (intern st (infixSym op l r))
    | .opaque1 a =>
      match walk c a (d + 1) st with
      | none => none
      | some (_, st) => some (intern st .unknown)
    | .opaque2 a b =>
      match walk c a (d + 1) st with
      | none => none
      | some (_, st) =>
        match walk c b (d + 1) st with
        | none => none
        | some (_, st) => some (intern st .unknown)
    | .opaqueN xs =>
      match walkArgs c xs (d + 1) st with
      | none => none
      | some (_, st) => some (intern st .unknown)
    | .quant b body =>
      if quantifierCollision ∧ (st.env b).isSome then none else
      if quantifierBody then
        match walk c body (d + 1) st with
        | none => none
        | some (_, st) => some (intern st .unknown)
      else some (intern st .unknown)
    | .letE b rhs body =>
      match walk c rhs (d + 1) st with
      | none => none
      | some (r, st) =>
        if letCollision ∧ (st.env b).isSome then none else
        match walk c body (d + 1) {st with env := bindKey st.env b (some r)} with
        | none => none
        | some (k, st) => some (if letReturnsBody then k else r, {st with env := bindKey st.env b none})
    | .cond _ g x y =>
      match walk c g (d + 1) st with
      | none => none
      | some (k, st) =>
        let mark := st.facts.length
        match assume st k trueScope (d + 1) with
        | none => none
        | some st =>
          match walk c x (d + 1) st with
          | none => none
          | some (_, st) =>
            match assume {st with facts := st.facts.take mark} k falseScope (d + 1) with
            | none => none
            | some st =>
              match walk c y (d + 1) st with
              | none => none
              | some (_, st) => some (intern {st with facts := st.facts.take mark} .unknown)
    | .matchE s arms =>
      match walk c s (d + 1) st with
      | none => none
      | some (_, st) =>
        match walkArms c arms (d + 1) st with
        | none => none
        | some st => some (intern st .unknown)
    | .app head args =>
      match walkArgs c args (d + 1) st with
      | none => none
      | some (ks, st) =>
        match head, headBuiltin head ks with
        | .specFn n, _ =>
          if n = c.own then
            match (if selfCallChecked then descent c st ks else some st) with
            | none => none
            | some st => some (intern {st with calls := st.calls + 1} .unknown)
          else some (intern st (.call n ks))
        | _, some sym => some (intern st sym)
        | _, none =>
          if fallbackHead then
            match walk c head (d + 1) st with
            | none => none
            | some (_, st) => some (intern st .unknown)
          else some (intern st .unknown)

def walkArgs (c : Ctx) : Terms → Nat → State → Option (List Nat × State)
  | .nil, _, st => some ([], st)
  | .cons t ts, d, st =>
    match walk c t d st with
    | none => none
    | some (k, st) =>
      match walkArgs c ts d st with
      | none => none
      | some (ks, st) => some (k :: ks, st)

def walkArms (c : Ctx) : Arms → Nat → State → Option State
  | .nil, _, st => some st
  | .cons _ t rest, d, st =>
    match walk c t d st with
    | none => none
    | some (_, st) => walkArms c rest d st
end

/-- `new_descent` for distinct parameter binders. -/
def start (pids : List Nat) : State × List Nat :=
  pids.foldl (fun (acc : State × List Nat) p =>
    let (k, st) := intern acc.1 (.var p)
    ({st with env := bindKey st.env p (some k)}, acc.2 ++ [k]))
    (⟨[], fun _ => none, [], maxNodes, 0⟩, [])

/-- The first steps of `source_walk`, walking each clause at depth zero. -/
def walkList (c : Ctx) : List Term → State → Option (List Nat × State)
  | [], st => some ([], st)
  | t :: ts, st =>
    match walk c t 0 st with
    | none => none
    | some (k, st) =>
      match walkList c ts st with
      | none => none
      | some (ks, st) => some (k :: ks, st)

def assumeAll : List Nat → State → Option State
  | [], st => some st
  | g :: gs, st =>
    match assume st g true 0 with
    | none => none
    | some st => assumeAll gs st

def checkRequires (c : Ctx) (reqs : List Term) (st : State) : Option State :=
  match walkList c reqs st with
  | none => none
  | some (gs, st) => if st.calls ≠ 0 then none else assumeAll gs st

end NativeProof.RecursiveSchemas
