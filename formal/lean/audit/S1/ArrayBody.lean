import ArrayPlan
import WindowLists
import Instructions

/-! Execute the decoded helper. The source may be a copied byte, a checked
element of a slice or the payload of a moved box. An unused box is
dropped. The temporary slots follow all parameters. -/
namespace Makoto.S1.ArrayCall
open Loans

private def slice (g : Loan) : Bool :=
  match g.place.path with
  | [.range ..] => g.asSlice
  | _ => false

def Shape.owned (q : Shape) : Option Nat :=
  match q.source with
  | .drop _ owned | .take owned => some owned
  | _ => none

private def isMove : Operand → Bool
  | .move _ => true
  | _ => false

private def owns (q : Shape) :=
  q.owned.all fun i => q.plan.values.any fun b => b.1 == i && isMove b.2

def Shape.bodyChecks (q : Shape) : Bool :=
  owns q &&
  q.plan.values.all (fun b => isCopy b.2 || q.owned == some b.1) &&
  q.plan.loans.all (fun l => l.formal < q.args.length) &&
    q.plan.values.all (fun b => b.1 < q.args.length) &&
    q.plan.loans.any (fun l => l.formal == q.target && l.exclusive && slice l) &&
    match q.source with
    | .take _ => true
    | .value i | .drop i _ => q.plan.values.any (fun b => b.1 == i && isCopy b.2)
    | .get i _ => q.plan.loans.any (fun l => l.formal == i && slice l)

def Shape.body (q : Shape) (entry : Frame) : Option Frame := do
  let n := q.args.length
  let t ← (execute ⟨5,0⟩ entry (.bounds n (.const (.num .usize q.pos)) ⟨q.target,[]⟩)).toOption
  let dst : Place := ⟨q.target,[.index n]⟩
  match q.source with
  | .value i => (execute ⟨5,1⟩ t (.assign dst (.copy i))).toOption
  | .drop i owned =>
    let u ← (execute ⟨5,1⟩ t (.assign dst (.copy i))).toOption
    (execute ⟨5,2⟩ u (.drop ⟨owned,[]⟩)).toOption
  | .take owned =>
    let u ← (execute ⟨5,1⟩ t (.bind (n+1) (.unbox (.move owned)))).toOption
    (execute ⟨5,2⟩ u (.assign dst (.copy (n+1)))).toOption
  | .get i k =>
    let u ← (execute ⟨5,1⟩ t (.bounds (n+1) (.const (.num .usize k)) ⟨i,[]⟩)).toOption
    let w ← (execute ⟨5,2⟩ u (.bind (n+2) (.load ⟨i,[.index (n+1)]⟩))).toOption
    (execute ⟨5,3⟩ w (.assign dst (.copy (n+2)))).toOption

def Shape.selected (q : Shape) (entry : Frame) : Option Value :=
  match q.source with
  | .value i | .drop i _ => entry i
  | .take owned => do
    let .box x ← entry owned | none
    return x
  | .get i k => do
    let .array ys ← entry i | none
    ys[k]?

structure Shape.Effect (q : Shape) (entry out : Frame) : Prop where
  store : ∃ x ys, q.selected entry = some x ∧ x.allowed .read = true ∧
    entry q.target = some (.array ys) ∧ q.pos < ys.length ∧
    out q.target = some (.array (ys.set q.pos x))
  frame : ∀ i, i < q.args.length → i ≠ q.target → q.owned ≠ some i → out i = entry i
  consumed : ∀ i, q.owned = some i → out i = none

variable {s t entry out : Frame} {xs ys : List Value} {x : Value}
  {i j k n : Nat} {q : Shape} {g : Loan}

private def InputOK (s entry : Frame) (g : Loan) :=
  ∃ v, entry g.formal = some v ∧ v.allowed .read = true ∧ v.allowed .copy = true ∧
    match g.place.path with
    | [.range l h] => ∃ ys lo hi, v = .array ys ∧ index s l = some lo ∧
        index s h = some hi ∧ ys.length = hi-lo
    | _ => True

private theorem input (bound : Mixed.Bound s q.plan entry)
    (root : Mixed.caller s q.plan 0 = some (.array xs))
    (live : ∀ x ∈ xs, x.allowed .read = true) (copyable : ∀ x ∈ xs, x.allowed .copy = true)
    (mem : g ∈ q.plan.loans) (valid : Window.Valid (Mixed.caller s q.plan) 0 xs.length g) : InputOK (Mixed.caller s q.plan) entry g := by
  obtain ⟨v,read,slot⟩ := bound.loans g mem
  cases valid with
  | elem i ex idx lt =>
    rw [Window.read_atIndex root idx (List.getElem?_eq_getElem lt),
      if_pos (live _ (List.getElem_mem _))] at read
    cases read
    exact ⟨_,slot,live _ (List.getElem_mem _),copyable _ (List.getElem_mem _),trivial⟩
  | range i ex a left right ord hi =>
    have readOK : allowedAll .read (a.slice xs) = true :=
      allowed_all_iff.mpr fun _ h => live _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
    have copyOK : allowedAll .copy (a.slice xs) = true :=
      allowed_all_iff.mpr fun _ h => copyable _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
    rw [Window.read_slice root left right ord hi,if_pos readOK] at read
    cases read
    exact ⟨_,slot,readOK,copyOK,_,_,_,rfl,left,right,Range.slice_length ord hi⟩

private theorem give_back (inputOK : InputOK s entry g) (effect : q.Effect entry out)
    (lt : g.formal < q.args.length) (off : q.owned ≠ some g.formal) : Window.Returned s out g := by
  intro _
  obtain ⟨v,slot,live,_,size⟩ := inputOK
  by_cases eq : g.formal = q.target
  · obtain ⟨x,ys,_,good,src,_,dst⟩ := effect.store
    rw [eq,src] at slot
    cases slot
    rw [eq]
    refine ⟨_,dst,?_,?_⟩
    · apply allowed_all_iff.mpr
      intro a mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact allowed_all_iff.mp live a old
      exact good
    · split <;> try exact trivial
      rename_i _ _ path
      rw [path] at size
      obtain ⟨zs,lo,hi,same,left,right,len⟩ := size
      cases same
      exact ⟨_,lo,hi,rfl,left,right,by simpa using len⟩
  exact ⟨_,(effect.frame _ lt eq off).trans slot,live,size⟩

mutual
  private theorem readable (v : Value) (ok : v.allowed .copy = true) : v.allowed .read = true := by
    cases v <;> try rfl
    all_goals first | contradiction | exact readableAll _ ok | skip
    rename_i o
    cases o with
    | none => rfl
    | some val => exact readable val ok

  private theorem readableAll (vs : List Value) (ok : allowedAll .copy vs = true) :
      allowedAll .read vs = true := by
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [allowedAll,Bool.and_eq_true] at ok ⊢
      exact ⟨readable v ok.1,readableAll vs ok.2⟩
end

private def mark (s : Frame) (n : Nat) := setSlot s n (some (.num .usize 0))

private theorem mark_index (s : Frame) (n : Nat) : index (mark s n) n = some 0 := by
  simp [index,mark,setSlot,Value.num,guard,show Ty.usize.Fits 0 by decide]

private theorem bounds (loc : Makoto.S1.Site) (slot : s i = some (.array ys))
    (live : allowedAll .read ys = true) (len : 0 < ys.length) :
    execute loc s (.bounds n (.const (.num .usize 0)) ⟨i,[]⟩) = .ok (mark s n) := by
  have seen : readView s ⟨i,[]⟩ = some ⟨.array ys,some⟩ := by
    simp [readView,view,slot,descend,Value.allowed,live]
  have constant : operand s (.const (.num .usize 0)) = some (.num .usize 0,s) := rfl
  simp only [Value.num] at constant
  simp only [execute,constant,Bind.bind,Except.bind,need,seen,Value.num,Value.elems]
  rw [if_neg (by omega)]
  rfl

private theorem load (slot : s i = some (.array ys)) (idx : index s n = some 0)
    (hit : ys[0]? = some x) (copy : x.allowed .copy = true) :
    execute ⟨5,2⟩ s (.bind k (.load ⟨i,[.index n]⟩)) = .ok (setSlot s k (some x)) := by
  simp [execute,eval,readView,view,slot,descend,idx,hit,View.child,copy,need,Bind.bind,Except.bind]
  <;> rfl

private theorem store (loc : Makoto.S1.Site) (slot : s i = some (.array ys))
    (idx : index s n = some 0) (len : 0 < ys.length) (value : s j = some x)
    (copy : x.allowed .copy = true) :
    execute loc s (.assign ⟨i,[.index n]⟩ (.copy j)) =
      .ok (setSlot s i (some (.array (ys.set 0 x)))) := by
  have op : operand s (.copy j) = some (x,s) := by simp [operand,readSlot,value,copy,guard]
  have assignOK : assign s ⟨i,[.index n]⟩ x = some (setSlot s i (some (.array (ys.set 0 x)))) := by
    simp [assign,view,slot,descend,idx,List.getElem?_eq_getElem len,View.child]
  simp only [execute,op,need,Bind.bind,Except.bind,assignOK]

private theorem from_value (pos : q.pos = 0) (target : q.target < q.args.length)
    (slot : entry q.target = some (.array ys)) (live : allowedAll .read ys = true)
    (len : 0 < ys.length) (src : q.source = .value i) (arg : i < q.args.length)
    (get : entry i = some x) (copy : x.allowed .copy = true) :
    ∃ out, q.body entry = some out ∧ q.Effect entry out := by
  let t := mark entry q.args.length
  have step := bounds (n := q.args.length) ⟨5,0⟩ slot live len
  have h := store (s := t) (i := q.target) (j := i) ⟨5,1⟩
    ((slot_frame entry _ (Nat.ne_of_lt target)).trans slot) (mark_index _ _) len
    ((slot_frame entry _ (Nat.ne_of_lt arg)).trans get) copy
  refine ⟨setSlot t q.target (some (.array (ys.set 0 x))),?_,⟨x,ys,by simp [Shape.selected,src,get],readable _ copy,slot,
    by rwa [pos],?_⟩,?_,by simp [Shape.owned,src]⟩
  · dsimp only [t] at h ⊢
    simp [Shape.body,pos,src,Except.toOption,step,h]
  · rw [pos]
    exact if_pos rfl
  · intro j lt off _
    exact (slot_frame _ _ off).trans (slot_frame _ _ (Nat.ne_of_lt lt))

private theorem from_get (pos : q.pos = 0) (target : q.target < q.args.length)
    (slot : entry q.target = some (.array ys)) (live : allowedAll .read ys = true)
    (len : 0 < ys.length) (src : q.source = .get i 0) (arg : i < q.args.length)
    (get : entry i = some (.array xs)) (read : allowedAll .read xs = true)
    (copy : allowedAll .copy xs = true) (nz : 0 < xs.length) :
    ∃ out, q.body entry = some out ∧ q.Effect entry out := by
  let n := q.args.length
  let t := mark entry n
  let u := mark t (n+1)
  let x := xs[0]
  let w := setSlot u (n+2) (some x)
  have touch : xs[0]? = some x := List.getElem?_eq_getElem nz
  have good : x.allowed .copy = true := allowed_all_iff.mp copy x (List.getElem_mem _)
  have saved : t i = some (.array xs) := (slot_frame _ _ (Nat.ne_of_lt arg)).trans get
  have hold : u i = some (.array xs) :=
    (slot_frame _ _ (show i ≠ n+1 by unfold n; omega)).trans saved
  have keep (j : Nat) (h : j < n) : w j = entry j := by
    simp [w,u,t,mark,setSlot,show j ≠ n+2 by omega,show j ≠ n+1 by omega,(Nat.ne_of_lt h)]
  have idx : index w n = some 0 :=
    index_preserved (by omega) (index_preserved (by omega) (mark_index entry n) _) _
  have a := bounds (n := n) ⟨5,0⟩ slot live len
  have b := bounds (n := n+1) ⟨5,1⟩ saved read nz
  have c := load (s := u) (n := n+1) (k := n+2) hold (mark_index t _) touch good
  have d := store (s := w) (n := n) (j := n+2) (i := q.target) ⟨5,3⟩
    ((keep _ target).trans slot) idx len (if_pos rfl) good
  refine ⟨setSlot w q.target (some (.array (ys.set 0 x))),?_,
    ⟨x,ys,by simp [Shape.selected,src,get,touch],readable _ good,slot,
      by rwa [pos],by rw [pos]; exact if_pos rfl⟩,?_,by simp [Shape.owned,src]⟩
  · dsimp only [w,u,t,n] at a b c d ⊢
    simp [Shape.body,pos,src,Except.toOption,a,b,c,d]
  · intro j lt off _
    exact (slot_frame _ _ off).trans (keep j lt)

private theorem copy_bound (bound : Mixed.Bound s q.plan entry) (mem : (i,.copy j) ∈ q.plan.values) :
    ∃ x, entry i = some x ∧ x.allowed .copy = true := by
  obtain ⟨x,t,op,h⟩ := bound.values _ mem
  obtain ⟨v,read,done⟩ := Option.bind_eq_some_iff.mp op
  cases done
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,allowed,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  exact ⟨_,h,by simpa [guard] using allowed⟩

private theorem discard {z : Int} (got : s i = some (.box (.num .u8 z))) :
    execute ⟨5,2⟩ s (.drop ⟨i,[]⟩) = .ok (setSlot s i none) := by
  simp [execute,need,dropPlace,readView,view,got,descend,Value.allowed,Value.num,
    Value.mustCopy]
  <;> rfl

private theorem unpack {z : Int} (got : s i = some (.box (.num .u8 z))) :
    execute ⟨5,1⟩ s (.bind (n+1) (.unbox (.move i))) =
      .ok (setSlot (setSlot s i none) (n+1) (some (.num .u8 z))) := by
  have step : operand s (.move i) = some (.box (.num .u8 z),setSlot s i none) := by
    simp [operand,readSlot,got,Value.allowed,Value.num,Value.mustCopy,guard]
    rfl
  simp only [execute,eval,step,Bind.bind,Except.bind,need]
  rfl

private theorem from_drop {z : Int} (pos : q.pos = 0) (target : q.target < q.args.length)
    (slot : entry q.target = some (.array ys)) (live : allowedAll .read ys = true)
    (len : 0 < ys.length) (src : q.source = .drop i k) (arg : i < q.args.length)
    (get : entry i = some x) (copy : x.allowed .copy = true)
    (lt : k < q.args.length) (box : entry k = some (.box (.num .u8 z))) :
    ∃ out, q.body entry = some out ∧ q.Effect entry out := by
  have sep : k ≠ q.target := by
    intro eq
    rw [eq,slot] at box
    cases box
  let t := mark entry q.args.length
  let u := setSlot t q.target (some (.array (ys.set 0 x)))
  have step := bounds (n := q.args.length) ⟨5,0⟩ slot live len
  have h := store (s := t) (i := q.target) (j := i) ⟨5,1⟩
    ((slot_frame entry _ (Nat.ne_of_lt target)).trans slot) (mark_index _ _) len
    ((slot_frame entry _ (Nat.ne_of_lt arg)).trans get) copy
  have drop := discard (s := u) (i := k) (z := z)
    ((slot_frame _ _ sep).trans ((slot_frame _ _ (Nat.ne_of_lt lt)).trans box))
  refine ⟨setSlot u k none,?_,⟨x,ys,by simp [Shape.selected,src,get],readable _ copy,slot,
    by rwa [pos],?_⟩,?_,?_⟩
  · dsimp only [u,t] at h drop ⊢
    simp [Shape.body,pos,src,Except.toOption,step,h,drop]
  · rw [pos,slot_frame _ _ (Ne.symm sep)]
    exact if_pos rfl
  · intro j hj off ne
    have diff : j ≠ k := fun eq => ne (by simp [Shape.owned,src,eq])
    exact (slot_frame _ _ diff).trans ((slot_frame _ _ off).trans (slot_frame _ _ (Nat.ne_of_lt hj)))
  · intro j eq
    simp only [Shape.owned,src,Option.some.injEq] at eq
    subst j
    exact if_pos rfl

private theorem from_take {z : Int} (pos : q.pos = 0) (target : q.target < q.args.length)
    (slot : entry q.target = some (.array ys)) (live : allowedAll .read ys = true)
    (len : 0 < ys.length) (src : q.source = .take k)
    (lt : k < q.args.length) (box : entry k = some (.box (.num .u8 z))) :
    ∃ out, q.body entry = some out ∧ q.Effect entry out := by
  have sep : k ≠ q.target := by
    intro eq
    rw [eq,slot] at box
    cases box
  let n := q.args.length
  let t := mark entry n
  let v := Value.num .u8 z
  let u := setSlot (setSlot t k none) (n+1) (some v)
  have a := bounds (n := n) ⟨5,0⟩ slot live len
  have b := unpack (s := t) (n := n) (i := k) (z := z)
    ((slot_frame _ _ (Nat.ne_of_lt lt)).trans box)
  have idx : index u n = some 0 := by
    have old := mark_index entry n
    simpa [index,u,t,setSlot,show n ≠ k by unfold n; omega] using old
  have keep (j : Nat) (hj : j < n) (off : j ≠ k) : u j = entry j := by
    simp [u,t,mark,setSlot,off,show j ≠ n+1 by omega,Nat.ne_of_lt hj]
  have c := store (s := u) (i := q.target) (j := n+1) (x := v) ⟨5,2⟩
    ((keep q.target target (Ne.symm sep)).trans slot) idx len (if_pos rfl) rfl
  refine ⟨setSlot u q.target (some (.array (ys.set 0 v))),?_,
    ⟨v,ys,by simp [Shape.selected,src,box,v],rfl,slot,by rwa [pos],by rw [pos]; exact if_pos rfl⟩,
    ?_,?_⟩
  · dsimp only [u,t,n,v] at a b c ⊢
    simp [Shape.body,pos,src,Except.toOption,a,b,c]
  · intro j hj off ne
    have diff : j ≠ k := fun eq => ne (by simp [Shape.owned,src,eq])
    exact (slot_frame _ _ off).trans (keep _ hj diff)
  · intro j eq
    simp only [Shape.owned,src,Option.some.injEq] at eq
    subst j
    have diff : k ≠ n+1 := by unfold n; omega
    exact (slot_frame _ _ sep).trans ((slot_frame _ _ diff).trans (if_pos rfl))

private theorem owner_mem (owner : owns q = true) (eq : q.owned = some i) :
    ∃ j, (i,.move j) ∈ q.plan.values := by
  simp only [owns,eq,Option.all_some,List.any_eq_true] at owner
  obtain ⟨⟨k,o⟩,mem,info⟩ := owner
  simp only [Bool.and_eq_true,beq_iff_eq] at info
  obtain ⟨rfl,move⟩ := info
  cases o <;> try contradiction
  exact ⟨_,mem⟩

private theorem distinct_owner (wire : q.Wired) (owner : owns q = true) (mem : g ∈ q.plan.loans) :
    q.owned ≠ some g.formal := by
  intro eq
  obtain ⟨j,inValues⟩ := owner_mem owner eq
  have ok := wire.2.1
  simp only [Mixed.Plan.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  have names := ok.1.1.1.1
  simp only [Mixed.Plan.formals,List.Nodup,List.pairwise_append] at names
  exact names.2.2 _ (List.mem_map_of_mem mem) _
    (List.mem_append_left _ (List.mem_map_of_mem inValues)) rfl

theorem Shape.Effect.all_moved (eff : q.Effect entry out) (ok : q.bodyChecks = true)
    (moved : (i,.move j) ∈ q.plan.values) : out i = none := by
  simp only [bodyChecks,Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.1.1.1.1.2 _ moved
  exact eff.consumed i (by simpa [isCopy] using h)

theorem Shape.body_ok (wire : q.Wired) (ok : q.bodyChecks = true)
    (first : q.pos = 0 ∧ q.target ∈ q.needs ∧
      match q.source with | .get i k => k = 0 ∧ i ∈ q.needs | _ => True)
    (bound : Mixed.Bound s q.plan entry)
    (valid : ∀ g ∈ q.plan.loans, Window.Valid (Mixed.caller s q.plan) 0 xs.length g)
    (root : Mixed.caller s q.plan 0 = some (.array xs))
    (live : ∀ x ∈ xs, x.allowed .read = true) (copyable : ∀ x ∈ xs, x.allowed .copy = true)
    (needs : ∀ i ∈ q.needs, ∃ ys, entry i = some (.array ys) ∧ 0 < ys.length)
    (boxes : ∀ i j, (i,.move j) ∈ q.plan.values →
      ∃ x : Int, entry i = some (.box (.num .u8 x))) :
    ∃ out, q.body entry = some out ∧ q.Effect entry out ∧
      ∀ g ∈ q.plan.loans, Window.Returned (Mixed.caller s q.plan) out g := by
  simp only [bodyChecks,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true,
    beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨owner,_⟩,loanIds⟩,valIds⟩,target⟩,which⟩ := ok
  obtain ⟨pos,need,sel⟩ := first
  have safe (g : Loan) (mem : g ∈ q.plan.loans) :=
    input bound root live copyable mem (valid g mem)
  have sliceReady {i : Nat} (loan : Loan) (mem : loan ∈ q.plan.loans) (eq : loan.formal = i)
      (req : i ∈ q.needs) :
      i < q.args.length ∧ ∃ ys, entry i = some (.array ys) ∧ allowedAll .read ys = true ∧
        allowedAll .copy ys = true ∧ 0 < ys.length := by
    obtain ⟨ys,value,len⟩ := needs _ req
    obtain ⟨v,init,r,c,_⟩ := safe loan mem
    rw [eq,value] at init
    cases init
    exact ⟨eq ▸ loanIds _ mem,_,value,r,c,len⟩
  obtain ⟨g,member,eq,_⟩ := target
  obtain ⟨lt,ys,dst,ready,_,len⟩ := sliceReady g member eq.1 need
  have distinct (g : Loan) (m : g ∈ q.plan.loans) := distinct_owner wire owner m
  have owned (k : Nat) (eq : q.owned = some k) :
      k < q.args.length ∧ ∃ z : Int, entry k = some (.box (.num .u8 z)) := by
    obtain ⟨j,m⟩ := owner_mem owner eq
    exact ⟨valIds _ m,boxes _ _ m⟩
  suffices ∃ out, q.body entry = some out ∧ q.Effect entry out by
    obtain ⟨out,run,eff⟩ := this
    exact ⟨out,run,eff,fun g m => give_back (safe g m) eff (loanIds g m) (distinct g m)⟩
  cases src : q.source with
  | value i =>
    rw [src] at which
    obtain ⟨⟨j,o⟩,member,info⟩ := List.any_eq_true.mp which
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp info).1
    have copy := (Bool.and_eq_true_iff.mp info).2
    cases o <;> try contradiction
    change j = i at eq
    subst j
    obtain ⟨x,seen,allow⟩ := copy_bound bound member
    exact from_value pos lt dst ready len src (valIds _ member) seen allow
  | drop i k =>
    obtain ⟨klt,z,box⟩ := owned k (by rw [Shape.owned,src])
    rw [src] at which
    obtain ⟨⟨j,o⟩,member,info⟩ := List.any_eq_true.mp which
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp info).1
    have copy := (Bool.and_eq_true_iff.mp info).2
    cases o <;> try contradiction
    change j = i at eq
    subst j
    obtain ⟨x,seen,allow⟩ := copy_bound bound member
    exact from_drop pos lt dst ready len src (valIds _ member) seen allow klt box
  | take k =>
    obtain ⟨klt,z,box⟩ := owned k (by rw [Shape.owned,src])
    exact from_take pos lt dst ready len src klt box
  | get i k =>
    rw [src] at which sel
    obtain ⟨rfl,req⟩ := sel
    obtain ⟨source,mem,info⟩ := List.any_eq_true.mp which
    have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp info).1
    obtain ⟨arg,_,slot,r,c,nz⟩ := sliceReady source mem same req
    exact from_get pos lt dst ready len src arg slot r c nz

end Makoto.S1.ArrayCall
