import StatsConsumerBind

/-! Read every clause of a saturating two-counter contract and relate
    the postcondition on mutable slot zero to both mathematical minima.
    The ordinary meaning of a coercion cannot establish order, so order
    is derived from the separate direct inequality. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Counter
open Schema
open StatsRefinement (Layout maximum)
set_option autoImplicit false
set_option maxHeartbeats 6000000

def args (l : Layout) (r s a b : Int) : List Value :=
  [StatsRefinement.value l r s,number a l.word,number b l.word]

def throughBase (l : Layout) (i j : Nat) : Spec → Bool
  | ⟨.Lift ⟨.Field ⟨.Coerce ⟨.Local 0,.Refined n,_⟩,.Struct base,_⟩ k,.Int t,_⟩,.MathInt,_⟩ =>
    decide (n = i ∧ base = l.base ∧ k = j ∧ t = l.word)
  | _ => false

def invariant (l : Layout) (i : Nat) : Spec → Bool
  | ⟨.Binary .Le a b,.Bool,_⟩ => throughBase l i 1 a && throughBase l i 0 b
  | _ => false

def now (l : Layout) (i j : Nat) : Spec → Bool
  | ⟨.Lift ⟨.Field ⟨.Local 0,.Refined n,_⟩ k,.Int t,_⟩,.MathInt,_⟩ =>
    decide (n = i ∧ k = j ∧ t = l.word)
  | _ => false

def ordered (l : Layout) (i : Nat) : Spec → Bool
  | ⟨.Binary .Le a b,.Bool,_⟩ => now l i 1 a && now l i 0 b
  | _ => false

def sum (l : Layout) (i j : Nat) : Spec → Bool
  | ⟨.Binary .Add
      ⟨.Lift ⟨.Field ⟨.Old ⟨.Local 0,.Refined n,_⟩,.Refined m,_⟩ k,.Int t,_⟩,.MathInt,_⟩
      ⟨.Lift ⟨.Local z,.Int u,_⟩,.MathInt,_⟩,.MathInt,_⟩ =>
    decide (n = i ∧ m = i ∧ k = j ∧ t = l.word ∧ u = l.word ∧ z = j+1)
  | _ => false

def limit (l : Layout) : Spec → Bool
  | ⟨.Int s,.MathInt,_⟩ => decide (s.toInt? = some (maximum l))
  | _ => false

def equation (l : Layout) (i j : Nat) (cap : Spec → Bool) : Spec → Bool
  | ⟨.Binary .Eq target ⟨.If ⟨.Binary .Le a b,.Bool,_⟩ c d,.MathInt,_⟩,.Bool,_⟩ =>
    now l i j target && sum l i j a && cap b && sum l i j c && cap d
  | _ => false

def clauses (l : Layout) (i : Nat) (g : Func) : Bool :=
  match g.requires,g.ensures with
  | [⟨pre,.Refinement,_⟩],
    [⟨post,.Refinement,_⟩,⟨a,.SpecFile,_⟩,⟨b,.SpecFile,_⟩,⟨c,.SpecFile,_⟩] =>
    invariant l i pre && invariant l i post &&
    equation l i 0 (limit l) a && ordered l i b && equation l i 1 (now l i 0) c
  | _,_ => false

def params : List Param := [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩]

def declared (l : Layout) (i : Nat) (g : Func) : Bool :=
  match g.params,g.locals with
  | [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩], d :: a :: b :: _ =>
    decide (g.ret = .Unit ∧
      d.ty = .Refined i ∧ a.ty = .Int l.word ∧ b.ty = .Int l.word ∧
      d.ghost = false ∧ a.ghost = false ∧ b.ghost = false ∧
      g.mayDiverge = false) &&
    g.body.isSome && g.intrinsic.isNone && g.decreases.isEmpty && g.effects.isEmpty &&
    g.contractCases.isEmpty && g.traitContract.isNone && clauses l i g
  | _,_ => false

structure Signature (l : Layout) (i : Nat) (g : Func) : Prop where
  params : g.params = Counter.params
  ret : g.ret = .Unit
  slots : ∃ d a b tail, g.locals = d :: a :: b :: tail ∧ d.ty = .Refined i ∧
    a.ty = .Int l.word ∧ b.ty = .Int l.word
  body : g.body.isSome = true
  ends : g.mayDiverge = false
  contract : clauses l i g = true

variable {p : Program} {i j : Nat} {l : Layout} {g : Func} {t : Store} {v : Value}
variable {r s a b x y : Int} {e : Spec} {w : View}

theorem parts (known : declared l i g = true) : Signature l i g := by
  unfold declared at known
  split at known <;> try contradiction
  rename_i d e f rest pr slots
  simp only [Bool.and_eq_true,decide_eq_true_eq] at known
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rt,dt,et,ft,_,_,_,ends⟩,body⟩,_⟩,_⟩,_⟩,_⟩,_⟩,cs⟩ := known
  exact ⟨pr,rt,⟨d,e,f,rest,slots,dt,et,ft⟩,body,ends,cs⟩

variable [Meaning]

private theorem through (ok : throughBase l i j e = true) : mean p w e = .unit := by
  unfold throughBase at ok
  split at ok <;> try contradiction
  simp [mean,Image.unit]

private theorem compatible (ok : invariant l i e = true) : (mean p w e).yes := by
  unfold invariant at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rw [mean,through a,through b]
  simp [meanBinary,intOp,judgedYes,compared]

private theorem current (ok : now l i j e = true) (slot : (w.cur 0).children[j]? = some (.int x)) :
    mean p w e = .int x ∧ e.ty = .MathInt := by
  unfold now at ok
  split at ok <;> try contradiction
  simp only [decide_eq_true_eq] at ok
  obtain ⟨_,rfl,_⟩ := ok
  simp [mean,slot]

private theorem ordered_iff (ok : ordered l i e = true)
    (pair : w.cur 0 = .node .record [.int x,.int y]) : (mean p w e).yes ↔ y ≤ x := by
  unfold ordered at ok
  split at ok <;> try contradiction
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  rw [mean,(current (x := y) a (by rw [pair]; rfl)).1,(current (x := x) b (by rw [pair]; rfl)).1]
  simp [meanBinary,intOp,judgedYes,compared]

private theorem added (ok : sum l i j e = true)
    (prior : (w.old 0).children[j]? = some (.int r)) (arg : w.cur (j+1) = .int a) :
    mean p w e = .int (r+a) := by
  unfold sum at ok
  split at ok <;> try contradiction
  simp only [decide_eq_true_eq] at ok
  obtain ⟨_,_,rfl,_,_,rfl⟩ := ok
  simp [mean,meanBinary,intOp,numeric,prior,arg]

private theorem limit_ok (ok : limit l e = true) : mean p w e = .int (maximum l) := by
  unfold limit at ok
  split at ok <;> try contradiction
  simp only [decide_eq_true_eq] at ok
  simp [mean,ok]

private theorem equation_iff {cap : Spec → Bool} {z : Int} (ok : equation l i j cap e = true)
    (slot : (w.cur 0).children[j]? = some (.int x))
    (prior : (w.old 0).children[j]? = some (.int r)) (arg : w.cur (j+1) = .int a)
    (capVal : ∀ q, cap q = true → mean p w q = .int z) :
    (mean p w e).yes ↔ x = min (r+a) z := by
  unfold equation at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨left,test⟩,limit'⟩,inc⟩,else'⟩ := ok
  obtain ⟨value,ty⟩ := current (p := p) left slot
  rw [mean,ty,value,mean,mean,added test prior arg,capVal _ limit',added inc prior arg,capVal _ else']
  simp [meanBinary,judgedYes,isBool,Static.strip,either,intOp,compared]
  split <;> simp <;> omega

theorem requires (known : declared l i g = true) : Requires p g (args l r s a b) := by
  have ck := parts known
  have within : Within p g (args l r s a b) := by
    obtain ⟨d,u,z,tail,slots,dt,ut,zt⟩ := ck.slots
    intro j val decl ty atArg atD slice
    match j with
    | 0 | 1 | 2 => simp [slots] at atD; subst decl; simp [dt,ut,zt] at slice
    | j+3 => simp [args] at atArg
  have ok := ck.contract
  unfold clauses at ok
  split at ok <;> try contradiction
  rename_i pre post first second last a1 a2 a3 a4 a5 req ens
  simp only [Bool.and_eq_true] at ok
  refine ⟨within,?_⟩
  rw [req]
  simpa using (compatible (p := p) (w := ⟨inputs (args l r s a b),inputs (args l r s a b),.unit,fun _ => .unit⟩)
    ok.1.1.1.1)

theorem promises (known : declared l i g = true) (atRoot : slot t 0 = StatsRefinement.value l x y) :
    Promises p g (args l r s a b) t v ↔
      x = min (r+a) (maximum l) ∧ y ≤ x ∧ y = min (s+b) x := by
  have ck := parts known
  have ok := ck.contract
  unfold clauses at ok
  split at ok <;> try contradiction
  rename_i pre post first second last a1 a2 a3 a4 a5 req ens
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,ord⟩,hi⟩,le⟩,lo⟩ := ok
  let init := inputs (args l r s a b)
  let w : View := ⟨finals g init t,init,image v,fun _ => .unit⟩
  have pair : w.cur 0 = .node .record [.int x,.int y] := by
    change finals g init t 0 = _
    rw [finals,show exclusive g 0 = true by rw [exclusive,ck.params]; rfl,if_pos rfl,atRoot]
    simp [StatsRefinement.value,number,image,label]
  have prior : w.old 0 = .node .record [.int r,.int s] := by
    simp [w,init,inputs,args,StatsRefinement.value,number,image,label]
  have left : (w.cur 0).children[0]? = some (.int x) := by rw [pair]; rfl
  have right : (w.cur 0).children[1]? = some (.int y) := by rw [pair]; rfl
  have add1 : w.cur 1 = .int a := by
    change finals g init t 1 = _
    rw [finals,show exclusive g 1 = false by rw [exclusive,ck.params]; rfl]
    simp [init,inputs,args,number,image,label]
  have add2 : w.cur 2 = .int b := by
    change finals g init t 2 = _
    rw [finals,show exclusive g 2 = false by rw [exclusive,ck.params]; rfl]
    simp [init,inputs,args,number,image,label]
  have high := equation_iff (p := p) (r := r) (z := maximum l) hi left (by rw [prior]; rfl) add1
    (fun _ proof => limit_ok proof)
  have low := equation_iff (p := p) (r := s) (z := x) lo right (by rw [prior]; rfl) add2
    (fun _ proof => (current proof left).1)
  change (∀ clause ∈ g.ensures, (mean p w clause.prop).yes) ↔ _
  simp only [ens,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,compatible ord,
    true_and,high,ordered_iff le pair,low]

end Makoto.S1.Raw.Full.Goal.Package.Counter
