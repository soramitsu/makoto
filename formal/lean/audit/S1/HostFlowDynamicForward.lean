import StatsCounterLoan

/-! Forward an exclusive counter pair with two shared word inputs.
    Check the decoded contract and both copy operands. The ordinary
    postcondition alone does not imply order, so the proof also
    recovers the actual saturated values in the restored local. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Counter.Forward
open Schema StatsRefinement
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

def operands : List Arg := [.Mut ⟨0,[]⟩,.Value (.Copy 1),.Value (.Copy 2)]

def inspect (p : Program) (f : Func) : Bool :=
  match f.params,f.locals,f.ensures,f.body with
  | [⟨0,.RefMut⟩,⟨1,.Ref⟩,⟨2,.Ref⟩],[d,a,b],[⟨e,.Refinement,_⟩],
    some [⟨.Call none (.Fn j) [.Mut ⟨0,[]⟩,.Value (.Copy 1),.Value (.Copy 2)] [],_,_⟩,
      ⟨.Return none,_,_⟩] =>
      match d.ty with
      | .Refined i => (recognize p i).any fun l =>
        decide (a.ty = .Int l.word ∧ b.ty = .Int l.word) && invariant l i e &&
        p.fns[j]?.any (declared l i)
      | _ => false
  | _,_,_,_ => false

variable {p : Program} {f g : Func} {i j : Nat} {l : Layout}
    {r s a b : Int} {vs : List Value}

def frame (v : Value) (l : Layout) (a b : Int) : Store :=
  ⟨[v,number a l.word,number b l.word],[],[]⟩

private theorem lend (recog : recognize p i = some l) (known : declared l i g = true) :
    Calls.lend p (Calls.elems p g) (frame (StatsRefinement.value l r s) l a b) 0 g.params operands =
      some (args l r s a b,[],targets 0,frame empty l a b) := by
  have ck := parts known
  obtain ⟨_,_,_,_,slots,ty,_⟩ := ck.slots
  have elem : Calls.elems p g 0 = false := by
    obtain ⟨_,_,_,found,base,_⟩ := StatsRefinement.declared recog
    simp [Calls.elems,slots,ty,Calls.slices,found,base]
  have moved : take (frame (StatsRefinement.value l r s) l a b) ⟨0,[]⟩ false =
      some (StatsRefinement.value l r s,frame empty l a b) := by
    simp [take,Full.partly,Full.cut,Full.locate,frame,Full.get,Full.resolve,patch,Store.replace,guard,
      StatsRefinement.value,number,Value.live,Value.every,filled]
  simp only [ck.params,params,operands,Calls.lend,Calls.pass,elem,moved]
  simp [targets,args,readOperand,load,Full.locate,frame,Full.get,Full.resolve,guard,
    number,Value.live,Value.every,filled,Value.owners,Kind.owns]

private theorem arguments {d x y : LocalDecl} (recog : recognize p i = some l)
    (good : Suits p f vs) (size : f.params.length = 3) (slots : f.locals = [d,x,y])
    (dt : d.ty = .Refined i) (xt : x.ty = .Int l.word) (yt : y.ty = .Int l.word) :
    ∃ r s a b, vs = args l r s a b := by
  have count := good.count.trans size
  match vs with
  | [v,a,b] =>
    have first := good.typed 0 v d rfl (by rw [slots]; rfl)
    have left := good.typed 1 a x rfl (by rw [slots]; rfl)
    have right := good.typed 2 b y rfl (by rw [slots]; rfl)
    rw [dt] at first
    rw [xt] at left
    rw [yt] at right
    obtain ⟨r,s,rfl,_,_⟩ := (typed_iff recog).mp first
    cases left with
    | gap bad => contradiction
    | number =>
      cases right with
      | gap bad => contradiction
      | number => exact ⟨r,s,_,_,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at count

variable [Meaning]

/-- The two shared word slots survive the exclusive call. The value
    back in the first slot satisfies the refinement even when the
    incoming pair was unordered. -/
theorem forward {Q : Store → Value → Prop} (L : Logic p f Q)
    {w : Window} {site last : Nat} {sp sq : Span}
    (rest : machine.rest w = [⟨.Call none (.Fn j) operands [],site,sp⟩,⟨.Return none,last,sq⟩])
    (recog : recognize p i = some l) (idx : p.fns[j]? = some g)
    (known : declared l i g = true) (may : L.may j) (different : g ≠ f)
    (done : ∀ t : Store, t.locals = [updated l r s a b,number a l.word,number b l.word] →
      Valid p i (slot t 0) → Q t unit) :
    ∀ n, L.Go n [.block w] (frame (StatsRefinement.value l r s) l a b) := by
  obtain ⟨next,found,left⟩ := viewed rest
  obtain ⟨last,ret,_⟩ := viewed left
  have ck := parts known
  intro n c stack
  refine L.call stack found idx ck.body may ?_
  intro inputs looks back t got
  rw [lend recog known] at got
  cases got
  refine ⟨requires known,fun _ => ⟨ck.ends,fun eq => (different eq).elim⟩,?_⟩
  intro v u out _ whole _ confirmed sent _ n' c' _ stack'
  obtain ⟨root,valid⟩ := postcondition recog known whole confirmed
  have restored := Counter.restored (d := frame (StatsRefinement.value l r s) l a b) (k := 0) (by simp [frame]) rfl root sent
  have tidy : out.locals = [updated l r s a b,number a l.word,number b l.word] := restored
  have good := done out tidy (by simpa [slot,tidy] using valid)
  have endStep : Calls.inside f out (.Return none) = .ok {data := out,result := some unit} := rfl
  have finish : L.Go n' [.block next] out := by
    refine instruct ret (by simp) (by simp [endStep]) ?_ ?_
    · intro change ok no; rw [endStep] at ok; cases ok; cases no
    · intro change _ ok some _; rw [endStep] at ok; cases ok; cases some; exact good
  exact finish c' stack'

private theorem compatible {e : Spec} {w : View} (ok : invariant l i e = true) :
    (mean p w e).yes := by
  have through {j : Nat} {q : Spec} (test : throughBase l i j q = true) :
      mean p w q = .unit := by
    unfold throughBase at test
    split at test <;> try contradiction
    simp [mean,Image.unit]
  unfold invariant at ok
  split at ok <;> try contradiction
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
  rw [mean,through x,through y]
  simp [meanBinary,intOp,judgedYes,compared]

theorem rule (ok : inspect p f = true) : Composed.BodyRule p f := by
  unfold inspect at ok
  split at ok <;> try contradiction
  rename_i d x y e _ j site sp last sq params slots ensures body
  split at ok <;> try contradiction
  rename_i i ty
  simp only [Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨l,recog,⟨⟨xt,yt⟩,inv⟩,g,idx,known⟩ := ok
  intro Q L code vs same _ good _ post _ within _ n
  rw [body] at same
  cases same
  obtain ⟨r,s,a,b,rfl⟩ := arguments recog good (by rw [params]; rfl) slots ty xt yt
  have diff : g ≠ f := by
    intro eq
    have ps := (parts known).params
    rw [eq,params] at ps
    cases ps
  have may := within j (by simp [calleesIn,callees])
  have exactStore : loaded f (args l r s a b) = frame (StatsRefinement.value l r s) l a b := by
    rw [loaded,slots]
    rfl
  rw [exactStore]
  refine forward L (site := site) (sp := sp) (last := last) (sq := sq)
    (machine.init _) recog idx known may diff ?_ n
  intro u _ _
  apply post
  intro c mem
  rw [ensures,List.mem_singleton] at mem
  subst c
  exact compatible inv

#print axioms forward
#print axioms rule
end Makoto.S1.Raw.Full.Goal.Package.Counter.Forward
