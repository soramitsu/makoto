import DataTree

namespace Makoto.S1.Raw.Data
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000

def bits : IntTy → Nat
  | .U8 | .I8 => 8
  | .U16 | .I16 => 16
  | .U32 | .I32 => 32
  | .U128 | .I128 => 128
  | .U64 | .I64 | .Usize => 64

def signed : IntTy → Bool
  | .I8 | .I16 | .I32 | .I64 | .I128 => true
  | _ => false

def inRange (t : IntTy) (n : Int) :=
  let limit : Int := 2 ^ bits t
  if signed t then decide (-limit ≤ 2*n ∧ 2*n < limit) else decide (0 ≤ n ∧ n < limit)

/-- Inputs must be complete. During execution a hole still occupies a
    coordinate of its original type, but cannot supply a value. -/
def fits (p : Program) (holes : Bool) : Nat → Ty → Value → Bool
  | 0,_,_ => false
  | _+1,_,.node .hole [] => holes
  | _+1,.Unit,.node .unit [] => true
  | _+1,.Bool,.node (.bit _) [] => true
  | _+1,.Int t,.node (.number n u) [] => decide (t = u) && inRange t n
  | k+1,.Box t,.node (.box _) [v] => fits p holes k t v
  | k+1,.Array t n,.node .array xs =>
    xs.length == n && xs.all (fits p holes k t)
  | k+1,.Struct i,.node (.record j) xs =>
    match p.types[i]? with
    | some (.Struct d) =>
      !d.linear && i == j && xs.length == d.fields.length &&
        (xs.zip d.fields).all fun (x,f) => fits p holes k f.ty x
    | _ => false
  | _,_,_ => false

structure Ticket where
  root : Nat
  path : List Nat
  dst : Nat
  width : Nat
  index : Nat
  deriving DecidableEq

structure Store where
  locals : List Value
  retired : List Nat := []
  tickets : List Ticket := []

def Store.ids (s : Store) := s.locals.flatMap Value.owners
def Store.inventory (s : Store) := s.retired ++ s.ids

def typed (p : Program) (f : Func) (s : Store) :=
  s.locals.length == f.locals.length &&
    (s.locals.zip f.locals).all fun (x,d) => fits p true 64 d.ty x

def init (p : Program) (f : Func) (args : List Value) : Option Store := do
  guard (args.length = f.params.length ∧ args.length ≤ f.locals.length)
  guard (f.params.zipIdx.all fun (param,i) => param.localId == i && decide (param.mode = .Value))
  guard (f.locals.all fun l => !l.ghost)
  guard (args.all Value.live)
  let s : Store := ⟨args ++ List.replicate (f.locals.length - args.length) empty,[],[]⟩
  guard (typed p f s && decide s.inventory.Nodup)
  return s

def Store.replace (s : Store) (i : Nat) (x : Value) : Option Store := do
  guard (i < s.locals.length)
  return {s with locals := s.locals.set i x, tickets := s.tickets.filter (·.dst != i)}

def Store.nat (s : Store) (i : Nat) : Option Nat := do
  let .node (.number n .Usize) [] ← s.locals[i]? | none
  guard (0 ≤ n)
  return n.toNat

/-- Convert mutable places to actual coordinates. Index temporaries need
    a ticket for this exact array including its path, width and index. -/
def resolve (s : Store) (root : Nat) : List Proj → List Nat → Value → Option (List Nat)
  | [],path,_ => some path
  | .Field i::rest,path,.node (.record _) xs => do
    resolve s root rest (path ++ [i]) (← xs[i]?)
  | .Deref::rest,path,.node (.box _) [v] => resolve s root rest (path ++ [0]) v
  | .Index d::rest,path,.node .array xs => do
    let i ← s.nat d
    guard (Ticket.mk root path d xs.length i ∈ s.tickets)
    resolve s root rest (path ++ [i]) (← xs[i]?)
  | _,_,_ => none

def locate (s : Store) (p : Place) : Option (Value × List Nat × Value) := do
  let owner ← s.locals[p.localId]?
  let path ← resolve s p.localId p.proj [] owner
  return (owner,path,← get path owner)

def load (s : Store) (p : Place) : Option Value := do
  let (_,_,x) ← locate s p
  guard x.live
  return x

def dropAt (s : Store) (p : Place) : Option Store := do
  guard (p.proj.all fun q => match q with | .Field _ => true | _ => false)
  let (root,path,v) ← locate s p
  guard (v.live && !v.owners.isEmpty)
  let next ← patch path root empty
  let t ← s.replace p.localId next
  return {t with retired := v.owners ++ s.retired}

def assign (s : Store) (p : Place) (v : Value) : Option Store := do
  let (root,path,old) ← locate s p
  guard (v.live && old.owners.isEmpty)
  s.replace p.localId (← patch path root v)

theorem loaded {s : Store} {p : Place} {v : Value} (ok : load s p = some v) :
    ∃ root path, s.locals[p.localId]? = some root ∧ resolve s p.localId p.proj [] root = some path ∧
      v.live = true ∧ get path root.physical = some v := by
  simp only [load,locate,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨root,h,path,pos,x,found,rfl⟩,_,live,rfl⟩ := ok
  have valid : x.live = true := by simpa [guard] using live
  exact ⟨root,path,h,pos,valid,visible path root x found valid⟩

theorem dropped {s t : Store} {p : Place} (ok : dropAt s p = some t) :
    ∃ root path old next, locate s p = some (root,path,old) ∧ old.live = true ∧
      old.owners ≠ [] ∧ t.retired = old.owners ++ s.retired ∧
      t.locals[p.localId]? = some next ∧ get path next = some empty ∧
      patch path root.physical unit = some next.physical ∧
      (∀ i, i ≠ p.localId → t.locals[i]? = s.locals[i]?) := by
  simp only [dropAt,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,⟨root,path,old⟩,atPlace,_,valid,next,changed,_,⟨_,inside,rfl⟩,rfl⟩ := ok
  have live : old.live = true ∧ old.owners ≠ [] := by simpa [guard] using valid
  have bound : p.localId < s.locals.length := by simpa [guard] using inside
  obtain ⟨gone,physical⟩ := hole changed
  refine ⟨root,path,old,next,atPlace,live.1,live.2,rfl,?_,gone,physical,?_⟩
  · simp [bound]
  · intro i ne
    simp [Ne.symm ne]

theorem indexed {s : Store} {root d : Nat} {rest : List Proj} {path out : List Nat}
    {xs : List Value} (ok : resolve s root (.Index d::rest) path (.node .array xs) = some out) :
    ∃ i, s.nat d = some i ∧ Ticket.mk root path d xs.length i ∈ s.tickets ∧ i < xs.length := by
  simp only [resolve,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨i,seen,_,ticket,x,found,_⟩ := ok
  exact ⟨i,seen,by simpa [guard] using ticket,(List.getElem?_eq_some_iff.mp found).choose⟩

#print axioms loaded
#print axioms dropped
#print axioms indexed
end Makoto.S1.Raw.Data
