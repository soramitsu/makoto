import FlowCore
import FlowTuple

/-! Independent rules-2 symbolic execution. Binder positions are local to
each path. Local version numbers, in contrast, are allocated item-wide. -/
namespace Makoto.S1.Bridge
namespace Emit

abbrev Scope := Nat → Option Term

structure Path where
  vars : Scope := fun _ => none
  decls : List (String × Carrier) := []
  facts : List Term := []

structure Supply where
  version : Nat → Nat := fun _ => 0
  raised : List (Nat × Goal) := []
  -- Newest first. A later break can carry an earlier allocation from a
  -- surviving sibling arm, so edge order does not determine binder order.
  allocated : List (String × Carrier) := []

structure Cursor where
  path : Path := {}
  supply : Supply := {}

def opTerm : Bin → Term → Term → Term
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .eq => .eq
  | .ne => .ne
  | .le => .le
  | .lt => .lt
  | .ge => .ge
  | .gt => .gt

def argument (p : Path) : Arg → Option Term
  | .reg i => p.vars i
  | .num n => some (.int n)
  | .flag b => some (.bool b)

def expr (σ : Scope) (r : Option Term) : Formula → Option Term
  | .reg i => σ i
  | .num n => some (.int n)
  | .result => r
  | .binary op a b => return opTerm op (← expr σ r a) (← expr σ r b)
  | .both a b => return .and (← expr σ r a) (← expr σ r b)

def word (v : Term) : Term := .and (.le (.int 0) v) (.le v (.int 4294967295))

def Cursor.learn (s : Cursor) (qs : List Term) : Cursor :=
  { s with path := { s.path with facts := s.path.facts ++ qs } }

def Cursor.raise (s : Cursor) (f : Proc) (site : Nat) (kind : String) (q : Term)
    (ordinal := 1) : Cursor :=
  let id := f.name ++ "#s" ++ toString site ++ "." ++ kind ++ "." ++ toString ordinal
  let goal : Goal := ⟨id,kind,s.path.decls,s.path.facts,q⟩
  { s with supply := { s.supply with raised := s.supply.raised ++ [(site,goal)] } }

def bundle (s : Cursor) (f : Proc) (site : Nat) (kind : String) (qs : List Term)
    (chain : Bool) : Cursor :=
  qs.zipIdx.foldl (fun t (q,i) =>
    let u := t.raise f site kind q (i+1)
    if chain then u.learn [q] else u) s

def spelling (k : Nat) : Origin → String
  | .source n 0 => "x" ++ toString k ++ "_" ++ n
  | .source n d => "x" ++ toString k ++ "s" ++ toString d ++ "_" ++ n
  | .temp i => "t" ++ toString i ++ "_" ++ toString k

def alloc (s : Cursor) (f : Proc) (dst : Nat) : Option (Cursor × Term × Bool) := do
  let slot ← f.locals[dst]?
  let k := s.supply.version dst
  let v := Term.var s.path.decls.length
  let name := spelling k slot.origin
  let d : String × Carrier := (name, if slot.isBool then .bool else .int)
  let bs := s.path.decls ++ [d]
  let vars := fun i => if i = dst then some v else s.path.vars i
  let next := fun i => if i = dst then k+1 else s.supply.version i
  let supply := {s.supply with version := next, allocated := d :: s.supply.allocated}
  return (⟨{s.path with vars, decls := bs}, supply⟩, v, slot.isBool)

def write (s : Cursor) (f : Proc) (dst : Nat) (value : Option Term) : Option Cursor := do
  let (u,v,b) ← alloc s f dst
  let t := u.learn ((value.map (Term.eq v)).toList)
  return if b then t else t.learn [word v]

def invoke (ds : Table) (f : Proc) (s : Cursor) (site dst j : Nat) (args : List Arg) :
    Option Cursor := do
  let .proc g ← ds[j]? | none
  guard (args.length = g.arity)
  let xs ← args.mapM (argument s.path)
  let σ : Scope := fun i => xs[i]?
  let reqs ← g.requires.mapM (expr σ none)
  let t := bundle s f site "precondition" reqs false
  let reply := Term.var t.path.decls.length
  let d : String × Carrier := ("cr" ++ toString site,.int)
  let supply := {t.supply with allocated := d :: t.supply.allocated}
  let (u,v,b) ← alloc ⟨{t.path with decls := t.path.decls ++ [d]},supply⟩ f dst
  guard (!b)
  let facts ← g.ensures.mapM (expr σ (some reply))
  return u.learn ([word reply] ++ facts ++ [.eq v reply])

-- Splice right-hand declarations after the left-hand suffix. Facts and
-- reaching definitions on the right are both relative to the old prefix.
def shift (base gap : Nat) : Term → Term
  | .var i => .var (if i < base then i else i + gap)
  | .int i => .int i
  | .bool b => .bool b
  | .truth b => .truth b
  | .add a b => .add (shift base gap a) (shift base gap b)
  | .sub a b => .sub (shift base gap a) (shift base gap b)
  | .mul a b => .mul (shift base gap a) (shift base gap b)
  | .eq a b => .eq (shift base gap a) (shift base gap b)
  | .ne a b => .ne (shift base gap a) (shift base gap b)
  | .lt a b => .lt (shift base gap a) (shift base gap b)
  | .le a b => .le (shift base gap a) (shift base gap b)
  | .gt a b => .gt (shift base gap a) (shift base gap b)
  | .ge a b => .ge (shift base gap a) (shift base gap b)
  | .and a b => .and (shift base gap a) (shift base gap b)
  | .or a b => .or (shift base gap a) (shift base gap b)
  | .imp a b => .imp (shift base gap a) (shift base gap b)
  | .iff a b => .iff (shift base gap a) (shift base gap b)
  | .not a => .not (shift base gap a)
  | .decide a => .decide (shift base gap a)
  | .bnot a => .bnot (shift base gap a)
  | .neg a => .neg (shift base gap a)
  | .ite c a b => .ite (shift base gap c) (shift base gap a) (shift base gap b)

def merge (f : Proc) (p : Path) (yes no : Term) (l r : Cursor) : Option Cursor := do
  let base := p.decls.length
  let rename := shift base (l.path.decls.length - base)
  let mark := p.facts.length + 1
  let facts := p.facts ++ [.or yes no] ++
    (l.path.facts.drop mark).map (Term.imp yes) ++
    (r.path.facts.drop mark).map (fun q => Term.imp no (rename q))
  let path : Path := { decls := l.path.decls ++ r.path.decls.drop base, facts }
  (List.range f.locals.length).foldlM (init := Cursor.mk path r.supply) fun t i => do
    let some a := l.path.vars i | return t
    let some b := (r.path.vars i).map rename | return t
    if a = b then
      let vars := fun j => if j = i then some a else t.path.vars j
      return { t with path := {t.path with vars} }
    let (u,v,_) ← alloc t f i
    return u.learn [.imp yes (.eq v a), .imp no (.eq v b)]

def writes (i : Nat) : Stmt → Bool
  | .put _ d _ | .binary _ d .. | .call _ d .. => i == d
  | .seq a b | .branch _ _ a b | .loop _ a _ _ _ b => writes i a || writes i b
  | _ => false

-- The decoded fragment has no move or drop. An initialized incoming
-- register remains live at the cut. Uninitialized temporaries stay absent.
def cutBy (f : Proc) (s : Cursor) (mark : Nat → Bool) : Option Cursor :=
  (List.range f.locals.length).foldlM (init := s) fun t i =>
    if mark i && (s.path.vars i).isSome then write t f i none
    else some t

def cut (f : Proc) (s : Cursor) (head body : Stmt) : Option Cursor :=
  cutBy f s (fun i => writes i head || writes i body)

def backEdge (back : Cursor) (f : Proc) (site : Nat)
    (invariants : List Term) (old now : List Term) : Cursor :=
  let kept := bundle back f site "invariant_preserved" invariants true
  kept.raise f site "termination" (Tuple.descent now old)

def run (ds : Table) (f : Proc) : Stmt → Cursor → Option (Option Path × Supply)
  | .skip, s => some (some s.path, s.supply)
  | .seq a b, s => do
    let (some p,u) ← run ds f a s | none
    run ds f b ⟨p,u⟩
  | .put _ d x, s => do
    let t ← write s f d (some (← argument s.path x))
    return (some t.path,t.supply)
  | .binary i d op x y, s => do
    let v := opTerm op (← argument s.path x) (← argument s.path y)
    let t ← match op with
      | .add | .sub | .mul => write (s.raise f i "overflow" (word v)) f d (some v)
      | _ => write s f d (some (.decide v))
    return (some t.path,t.supply)
  | .check i q, s => do
    let v ← expr s.path.vars none q
    return (some (s.learn [v]).path,(s.raise f i "assert" v).supply)
  | .call i d j args, s => do
    let t ← invoke ds f s i d j args
    return (some t.path,t.supply)
  | .branch _ test a b, s => do
    let v ← argument s.path test
    let yes := Term.eq v (.bool true)
    let no := Term.eq v (.bool false)
    let (l,u) ← run ds f a (s.learn [yes])
    let (r,w) ← run ds f b ⟨(s.learn [no]).path,u⟩
    match l,r with
    | some left, some right =>
      let t ← merge f s.path yes no ⟨left,u⟩ ⟨right,w⟩
      return (some t.path,t.supply)
    | none,none => return (none,w)
    | _,_ => none
  | .loop i head test qs rank body, s => do
    let start := bundle s f i "invariant_entry" (← qs.mapM (expr s.path.vars none)) true
    let fresh ← cut f ⟨s.path,start.supply⟩ head body
    let before := fresh.learn (← qs.mapM (expr fresh.path.vars none))
    let old ← rank.mapM (expr before.path.vars none)
    let (some p,u) ← run ds f head before | none
    let v ← argument p test
    let (some back,w) ← run ds f body ((Cursor.mk p u).learn [.eq v (.bool true)]) | none
    let invariants ← qs.mapM (expr back.vars none)
    let now ← rank.mapM (expr back.vars none)
    let last := backEdge ⟨back,w⟩ f i invariants old now
    return (some ((Cursor.mk p u).learn [.eq v (.bool false)]).path,last.supply)
  | .ret i x, s => do
    let v ← argument s.path x
    let qs ← f.ensures.mapM (expr s.path.vars (some v))
    return (none,(bundle s f i "postcondition" qs false).supply)
  | .brk .., _ | .cont .., _ => none

-- Stable order within a site. Structural recursion keeps the sorting
-- computation reducible in the kernel.
def insertSite (a : Nat × Goal) : List (Nat × Goal) → List (Nat × Goal)
  | [] => [a]
  | b :: rest => if a.1 ≤ b.1 then a :: b :: rest else b :: insertSite a rest

def item (ds : Table) : Item → Option (List Goal)
  | .external | .entry => some []
  | .proc f => do
    let s ← (List.range f.arity).foldlM (init := ({} : Cursor)) fun t i => write t f i none
    let reqs ← f.requires.mapM (expr s.path.vars none)
    let (none,u) ← run ds f f.body (s.learn reqs) | none
    return (u.raised.foldr insertSite []).map Prod.snd

end Emit

def generate (ds : Table) : Option (List Goal) := do
  return (← ds.mapM (Emit.item ds)).flatten

end Makoto.S1.Bridge
