import HostTypedIndexPath
import HostTypedSpecProjection

/-! Relational evaluation for the sequence reads in clauses. Only a
    subtree checked free of reads may be evaluated as an atom. A direct
    lookup must find an actual child. Calls use the supplied meaning on
    the evaluated arguments. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192

variable {p : Schema.Program} {r : Table} {m : Meaning} {v : View}
    {x y : Image} {a b e : Spec} {w : IntTy} {t : Schema.Ty} {sp : Span}

noncomputable def supplied (p : Schema.Program) (m : Meaning) (i : Nat)
    (t : Schema.Ty) (xs : List Image) : Image :=
  if isBool p t then judged (@Meaning.truth m i xs) else @Meaning.value m i xs

def resultCase (i : Nat) (name : String) (place : Span) (a b : Spec) (t : Schema.Ty) (s : Span) : Spec :=
  ⟨.Match ⟨.Result,.Option (.Int .Usize),place⟩
    [⟨.Some (some ⟨i,name,.Int .Usize,none⟩),a⟩,⟨.None,b⟩],t,s⟩

inductive ReadsAs (p : Schema.Program) (m : Meaning) : View → Spec → Image → Prop where
  | atom {v : View} {e : Spec} (plain : clear e = true) : ReadsAs p m v e (@mean m p v e)
  | old {v : View} {a : Spec} {t : Schema.Ty} {s : Span} {x : Image} (sub : ReadsAs p m {v with cur := v.old} a x) :
      ReadsAs p m v ⟨.Old a,t,s⟩ x
  | lift {v : View} {a : Spec} {t : Schema.Ty} {s : Span} {x : Image}
      (sub : ReadsAs p m v a x) : ReadsAs p m v ⟨.Lift a,t,s⟩ x
  | binary {v : View} {op : SpecBinOp} {a b : Spec} {t : Schema.Ty} {s : Span} {x y : Image} (left : ReadsAs p m v a x)
      (right : (gated op = true → x.yes) → ReadsAs p m v b y) :
      ReadsAs p m v ⟨.Binary op a b,t,s⟩ (meanBinary op (isBool p a.ty) x y)
  | machine {v : View} {op : MachineOp} {w : IntTy} {a b : Spec} {t : Schema.Ty} {s : Span} {x y : Image}
      (left : ReadsAs p m v a x) (right : ReadsAs p m v b y) :
      ReadsAs p m v ⟨.Machine op w [a,b],t,s⟩ (.int (wordMean op w x.num y.num))
  | read {v : View} {a b : Spec} {t : Schema.Ty} {s : Span} {x y z : Image}
      (base : ReadsAs p m v a x) (index : ReadsAs p m v b y)
      (lo : 0 ≤ y.num) (hit : x.children[y.num.toNat]? = some z) :
      ReadsAs p m v ⟨.SeqIndex a b,t,s⟩ z
  | call {v : View} {i : Nat} {xs : List Spec} {t : Schema.Ty} {s : Span}
      (values : Spec → Image) (all : ∀ a ∈ xs, ReadsAs p m v a (values a)) :
      ReadsAs p m v ⟨.Call i xs,t,s⟩ (supplied p m i t (xs.map values))
  | ranged {v : View} {i : Nat} {name : String} {lo hi a : Spec} {t : Schema.Ty} {s : Span} {x y : Image}
      (start : ReadsAs p m v lo x) (stop : ReadsAs p m v hi y)
      (values : Int → Image) (each : ∀ n, x.num ≤ n → n < y.num →
        ReadsAs p m (v.bind i (.int n)) a (values n)) :
      ReadsAs p m v ⟨.Forall [⟨i,name,.MathInt,some (lo,hi)⟩] a,t,s⟩
        (judged (∀ n, x.num ≤ n → n < y.num → (values n).yes))
  | hit {v : View} {i : Nat} {name : String} {place : Span} {a b : Spec} {t : Schema.Ty} {s : Span} {n : Int} {x : Image}
      (found : v.result = .node .some [.int n])
      (sub : ReadsAs p m (v.bind i (.int n)) a x) :
      ReadsAs p m v (resultCase i name place a b t s) x
  | miss {v : View} {i : Nat} {name : String} {place : Span} {a b : Spec} {t : Schema.Ty} {s : Span} {x : Image}
      (empty : v.result = .node .none [])
      (sub : ReadsAs p m v b x) : ReadsAs p m v (resultCase i name place a b t s) x

theorem many (m : Meaning) (p : Schema.Program) (v : View) (xs : List Spec) :
    @means m p v xs = xs.map (@mean m p v) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [means,ih,List.map_cons]

theorem someArm {i name place n} (ok : v.result = .node .some [.int n]) :
    @mean m p v (resultCase i name place a b t sp) = @mean m p (v.bind i (.int n)) a := by
  exact matchSome (z:=⟨i,name,.Int .Usize,none⟩)
    (e:=⟨.Result,.Option (.Int .Usize),place⟩) (w:=.Usize) rfl (by rw [mean,ok])

theorem noneArm {i name place} (ok : v.result = .node .none []) :
    @mean m p v (resultCase i name place a b t sp) = @mean m p v b := by
  exact matchNone (z:=⟨i,name,.Int .Usize,none⟩)
    (e:=⟨.Result,.Option (.Int .Usize),place⟩) (w:=.Usize) rfl (by rw [mean,ok])

#print axioms many
#print axioms someArm
#print axioms noneArm
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Bounds
