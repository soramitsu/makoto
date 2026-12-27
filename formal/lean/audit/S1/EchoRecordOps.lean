import EchoRecordData

/-! Individual operations run through the existing checked Core evaluator.
    All temporaries are in their declared types after each operation. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {g : Func} {u : Store} {i j k a : Nat} {v : V}
  {ty : Schema.Ty} {x y : Int} {b : Bool} {rv : Rvalue} {sp : Span} {site : Nat}

structure Set (p : Schema.Program) (g : Func) (u : Store) (i : Nat) (v : V)
    (kind : StmtKind) : Prop where
  good : Good p g (put u i v)
  value : (put u i v).locals[i]? = some v
  step : ∀ site sp, Exec p g [⟨kind,site,sp⟩] u (put u i v) 1

theorem setting (h : Local p g) (ok : Good p g u) (decl : types[i]? = some ty)
    (fit : Fit p ty v) (owner : v.owners = []) (live : v.live = true)
    (computed : compute u rv = .ok (v,u)) : Set p g u i v (.Let i rv) := by
  have next := ok.putAt h decl fit owner
  refine ⟨next,changed h ok decl _,fun n t => .atom True.intro ?_ next.typed⟩
  change Raw.Full.perform g u (.Let i rv) = .ok {data := put u i v}
  rw [Raw.Full.perform,computed]
  simp only [bind,Except.bind,assignSlot h ok decl live,must]
  rfl

theorem copyOp (h : Local p g) (ok : Good p g u) (decl : types[i]? = some (.Int .U64))
    (slot : u.locals[j]? = some (word x)) (wx : Word x) :
    Set p g u i (word x) (copyKind i j) := by
  refine setting h ok decl (wordFit p wx) (wordFree _) (wordLive _) ?_
  rw [compute,copy slot (wordLive _) (wordFree _)]
  rfl

theorem loadOp (h : Local p g) (ok : Good p g u) (decl : types[i]? = some (.Int .U64))
    (at' : load u ⟨0,[.Field j]⟩ = some (word x)) (wx : Word x) :
    Set p g u i (word x) (loadKind i j) := by
  refine setting h ok decl (wordFit p wx) (wordFree _) (wordLive _) ?_
  rw [compute,at']
  change (do require (word x).owners.isEmpty; return (word x,u) : X _) = _
  rw [wordFree]
  rfl

theorem addOp (h : Local p g) (ok : Good p g u) (decl : types[i]? = some (.Int .U64))
    (lhs : u.locals[j]? = some (word x)) (rhs : u.locals[k]? = some (word y)) (range : Word (x+y)) :
    Set p g u i (word (x+y)) (addKind i j k) :=
  setting h ok decl (wordFit p range) (wordFree _) (wordLive _)
    (calcBinary (copy lhs (wordLive _) (wordFree _)) (copy rhs (wordLive _) (wordFree _)) (add range))

theorem subOp (h : Local p g) (ok : Good p g u) (decl : types[i]? = some (.Int .U64))
    (slot : u.locals[j]? = some (word x)) (range : Word (top-x)) :
    Set p g u i (word (top-x)) (subKind i j) :=
  setting h ok decl (wordFit p range) (wordFree _) (wordLive _)
    (calcBinary (maxRead u) (copy slot (wordLive _) (wordFree _)) (sub range))

theorem maxOp (h : Local p g) (ok : Good p g u) (decl : types[i]? = some (.Int .U64)) :
    Set p g u i (word top) (maxKind i) := by
  refine setting h ok decl (wordFit p maxWord) (wordFree _) (wordLive _) ?_
  rw [compute,maxRead]; rfl

theorem leOp (h : Local p g) (ok : Good p g u) (decl : types[i]? = some .Bool)
    (lhs : u.locals[j]? = some (word x)) (rhs : u.locals[k]? = some (word y)) :
    Set p g u i (bit (decide (x ≤ y))) (leKind i j k) :=
  setting h ok decl rfl (bitFree _) (bitLive _)
    (calcBinary (copy lhs (wordLive _) (wordFree _)) (copy rhs (wordLive _) (wordFree _)) (le x y))

theorem branchOp (g : Func) (slot : u.locals[i]? = some (bit b)) (yes no : Block) :
    Calls.inside g u (.If (.Copy i) yes no) =
      .ok {data := u,advice := {condition := b}} := by
  change Raw.Full.perform g u (.If (.Copy i) yes no) = _
  rw [Raw.Full.perform,Raw.Full.branch,copy slot (bitLive _) (bitFree _)]
  rfl

theorem writeOp (h : Local p g)
    (slot : u.locals[i]? = some (word x)) {t : Store}
    (did : Raw.Full.assign u ⟨0,[.Field j]⟩ (word x) = some t) (typed : Good p g t) :
    Exec p g [⟨writeKind j i,site,sp⟩] u t 1 := by
  refine .atom True.intro ?_ typed.typed
  have yes : Calls.writable g 0 = true := by rw [Calls.writable,h.params]; rfl
  change Calls.write g u ⟨0,[.Field j]⟩ (.Copy i) = _
  simp only [Calls.write,yes,require,ite_true,bind,Except.bind,
    copy slot (wordLive _) (wordFree _),must,did]
  rfl

end Makoto.S1.EchoLock.Record
