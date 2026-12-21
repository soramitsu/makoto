import ForestGoals

/-! The next ordinal of a temporary, call site, shadow or SSA version
continues through both arms. Logical binders of the first arm are absent
from obligations of the second, but *both* arms supply guarded facts and
values to the continuation. Only roots written in the arms are joined. -/
namespace Makoto.S1.Forest
open Projection
open Cross (Vars Facts test array less asNum dec rank)
open Chain (edges chooseRoot)

def Cursor.enter (s : Cursor) : Cursor :=
  {s with base := s.base+1, site := s.site+2, temp := s.temp+1}

def modified (n : Nat) (y z : Cursor) : List Nat :=
  (List.range n).filter fun j => y.root j != z.root j

def merge (js : List Nat) (yes no : Cursor) : Cursor :=
  { no with
    root := fun j => if j ∈ js then no.base + js.idxOf j else yes.root j
    ver := fun j => if j ∈ js then no.ver j+1 else no.ver j
    base := no.base + js.length }

def choices (js : List Nat) (f : Nat) (yes no : Cursor) : Facts :=
  js.flatMap fun j =>
    chooseRoot (test f true) (test f false) (no.root j) (yes.root j) (no.base + js.idxOf j)

def Cursor.join (s : Cursor) (i t : Nat) (js : List Nat) (a b d : Piece) : Piece :=
  let f := Multi.guardFact s.base i t
  let v : Decl := ("t" ++ toString s.temp ++ "_0",.flag)
  let facts := [f] ++ edges (test s.base true) (test s.base false) a.facts ++
    d.facts.map (E.imp (test s.base false)) ++ choices js s.base a.next d.next
  ⟨merge js a.next d.next,
    [v] ++ a.vars ++ d.vars ++ js.map (fun j => version j (d.next.ver j+1)),facts,
    fun vs hs =>
      a.emit (vs ++ [v]) (hs ++ [f,test s.base true]) ++
      b.emit (vs ++ [v]) (hs ++ [f,test s.base false])⟩

def Code.gen (n i : Nat) : Cursor → Code → Piece
  | s,.done => ⟨s,[],[],fun _ _ => []⟩
  | s,.call g more => (s.single n i g).seq (more.gen n i (s.step g))
  | s,.branch t y z more =>
    let a := y.gen n i s.enter
    let b := z.gen n i {a.next with root := s.root, base := s.base+1}
    let d := z.gen n i {a.next with root := s.root}
    let fork := s.join i t (modified n a.next d.next) a b d
    fork.seq (more.gen n i fork.next)

def versions (n v : Nat) := (List.range n).map (fun i => version i v)
def inputs (n : Nat) : Vars := versions n 0 ++ [("x0_i",.int),("x0_x",.int)]
def arrays (ns : List Nat) (d : Nat) : Facts :=
  (List.range ns.length).map fun j => array (d+j) (size ns j)
def entry (ns : List Nat) (l : Nat) : Facts :=
  arrays ns 0 ++ [word 64 (.iv ns.length),word 8 (.iv (ns.length+1)),less ns.length l]
def start (n : Nat) : Cursor := ⟨id,fun _ => 0,n+2,0,0,0⟩

def initVars (n : Nat) := inputs n ++ [("x0_n",Kind.int)]
def setup (ns : List Nat) (l : Nat) := entry ns l ++ asNum (ns.length+2) (.iv ns.length)
-- Ukehi cuts only roots written in the body, in original slot order.
-- Shared-only and untouched inputs retain their entry version.
def cutVars (n : Nat) (js : List Nat) :=
  initVars n ++ js.map (fun i => version i 1) ++ [("x1_n",Kind.int),("t0_0",Kind.flag)]
def countSlot (n : Nat) (js : List Nat) := n+3+js.length
def cutArrays (ns js : List Nat) : Facts :=
  js.map fun j => array (ns.length+3+js.idxOf j) (size ns j)
def cut (ns : List Nat) (l v : Nat) (js : List Nat) : Facts :=
  let r := countSlot ns.length js
  setup ns l ++ cutArrays ns js ++
    [word 64 (.iv r),less r v,.flagEq (.fv (r+1)) (.flagGt (.iv r) (.num 0)),test (r+1) true]
def loopVars (n : Nat) (js : List Nat) := cutVars n js ++ [ArrayCall.temp 1,("x2_n",Kind.int)]
def body (ns : List Nat) (l v : Nat) (js : List Nat) : Facts :=
  let r := countSlot ns.length js
  cut ns l v js ++ asNum (r+2) (dec r 1) ++ asNum (r+3) (.iv (r+2))
def loop (n : Nat) (js : List Nat) : Cursor :=
  ⟨fun i => if i ∈ js then n+3+js.idxOf i else i,
   fun i => if i ∈ js then 1 else 0,countSlot n js+4,5,2,0⟩

def guarded (n : Nat) := inputs n ++ [("t0_0",Kind.flag)]
def recTest (ns : List Nat) (l : Nat) : Facts :=
  let n := ns.length
  entry ns l ++ [.flagEq (.fv (n+2)) (.flagGt (.iv n) (.num 0)),test (n+2) true]
def callBody (ns : List Nat) (l : Nat) := recTest ns l ++ asNum (ns.length+3) (dec ns.length 1)
def recVars (n : Nat) := guarded n ++ [("x0_j",Kind.int)]
def recur (n : Nat) : Cursor := ⟨id,fun _ => 0,n+4,3,1,0⟩

def Shape.caller (q : Shape) : List Row :=
  let n := q.sizes.length
  match q.form with
  | .straight l => (q.code.gen n n (start n)).emit (inputs n) (entry q.sizes l)
  | .loop l v =>
    let js := cuts n q.code
    let r := countSlot n js
    let p := q.code.gen n (r+3) (loop n js)
    let hs := body q.sizes l v js
    let vs := loopVars n js ++ p.vars
    let after := hs ++ p.facts
    [row "fill" 1 "invariant_entry" 1 (initVars n) (setup q.sizes l) (less (n+2) v),
     row "fill" 1 "invariant_preserved" 1 vs after (less (r+3) v),
     row "fill" 1 "termination" 1 vs (after ++ [less (r+3) v]) (rank r (r+3)),
     row "fill" 3 "overflow" 1 (cutVars n js) (cut q.sizes l v js) (word 64 (dec r 1))] ++
    p.emit (loopVars n js) hs
  | .recur l =>
    let p := q.code.gen n (n+3) (recur n)
    let hs := callBody q.sizes l
    let vs := recVars n ++ p.vars
    let after := hs ++ p.facts
    [row "fill" 2 "overflow" 1 (guarded n) (recTest q.sizes l) (word 64 (dec n 1))] ++
    p.emit (recVars n) hs ++
    [row "fill" p.next.site "precondition" 1 vs after (less (n+3) l),
     row "fill" p.next.site "termination" 1 vs after (rank n (n+3))]

def posts (ps : List (Nat × Nat)) (site : Nat) (rs : Nat → Nat) (vs : Vars) (hs : Facts) :=
  ps.zipIdx.map fun (post,j) =>
    row "fill" site "postcondition" (j+1) vs hs (Cross.lengthEq (rs post.1) post.2)

def loopExit (ns : List Nat) (l v : Nat) (js : List Nat) : Facts :=
  let r := countSlot ns.length js
  setup ns l ++ cutArrays ns js ++
    [word 64 (.iv r),less r v,.flagEq (.fv (r+1)) (.flagGt (.iv r) (.num 0)),test (r+1) false]

def replyFacts (q : Shape) (rs : Nat → Nat) (u : Nat) : Facts :=
  let n := q.sizes.length
  (List.range n).flatMap (fun j =>
    [array (u+j) (size q.sizes j),E.eq (.len (.bv (u+j))) (.len (.bv (rs j)))]) ++
  q.posts.map (fun p => Cross.lengthEq (u+p.1) p.2) ++
  (List.range n).map (fun j => E.bytesEq (.bv (u+n+j)) (.bv (u+j)))

def recJoin (n u : Nat) (facts : Facts) : Facts :=
  let y := test (n+2) true
  let z := test (n+2) false
  edges y z facts ++ (List.range n).flatMap fun j =>
    chooseRoot y z j (u+n+j) (u+n+n+j)

def recExit (q : Shape) (l : Nat) (p : Piece) : Facts :=
  let n := q.sizes.length
  entry q.sizes l ++ [.flagEq (.fv (n+2)) (.flagGt (.iv n) (.num 0))] ++
  recJoin n p.next.base (asNum (n+3) (dec n 1) ++ p.facts ++ replyFacts q p.next.root p.next.base)

def Shape.exit (q : Shape) : List Row :=
  let n := q.sizes.length
  match q.form with
  | .straight l =>
    let p := q.code.gen n n (start n)
    Forest.posts q.posts p.next.site p.next.root (inputs n ++ p.vars) (entry q.sizes l ++ p.facts)
  | .loop l v =>
    let js := cuts n q.code
    let p := q.code.gen n (countSlot n js+3) (loop n js)
    Forest.posts q.posts p.next.site (loop n js).root (cutVars n js) (loopExit q.sizes l v js)
  | .recur l =>
    let p := q.code.gen n (n+3) (recur n)
    let u := p.next.base
    let reply := (List.range n).map fun j =>
      ("cw" ++ toString p.next.site ++ "_" ++ toString j,Kind.bytes)
    let fresh := fun k => (List.range n).map fun i => version i (p.next.ver i+k)
    Forest.posts q.posts (p.next.site+1) (fun i => u+n+n+i)
      (recVars n ++ p.vars ++ reply ++ fresh 1 ++ fresh 2) (recExit q l p)

def Shape.core (q : Shape) := Chain.helper ++ q.caller

def Shape.goals (q : Shape) := q.core ++ q.exit

structure Matches (q : Shape) (v : Inventory) : Prop where
  raw : q.goals = v.rows
  printed : v.checked = true

end Makoto.S1.Forest
