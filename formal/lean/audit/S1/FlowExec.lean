import FlowCore
import Generator

/-! Executable projection for decoded u32 procedures. The checked Core
decoder supplies slot types, statement sites and argument order. Booleans
in local slots are represented by zero and one. Formula arithmetic is
mathematical and statement arithmetic checks its result before writing. -/
namespace Makoto.S1.Bridge

abbrev State := Nat → Option Int

def initial (xs : List Int) : State := fun i => xs[i]?

def set (s : State) (i : Nat) (v : Int) : State :=
  fun j => if j = i then some v else s j

def wf (x : Int) : Prop := 0 ≤ x ∧ x ≤ 4294967295
instance (x : Int) : Decidable (wf x) := by unfold wf; infer_instance

def fits (b : Bool) (x : Int) : Prop := if b then x = 0 ∨ x = 1 else wf x
instance (b : Bool) (x : Int) : Decidable (fits b x) := by unfold fits; infer_instance

def kind (f : Proc) (i : Nat) : Option Bool := (f.locals[i]?).map Slot.isBool

def read (s : State) : Arg → Int
  | .reg i => (s i).getD 0
  | .num n => n
  | .flag b => if b then 1 else 0

def argKind (f : Proc) : Arg → Option Bool
  | .reg i => kind f i
  | .num _ => some false
  | .flag _ => some true

def initialized (s : State) : Arg → Bool
  | .reg i => (s i).isSome
  | _ => true

def good (f : Proc) (s : State) (a : Arg) (b : Bool) : Prop :=
  initialized s a = true ∧ argKind f a = some b ∧ fits b (read s a)

instance (f : Proc) (s : State) (a : Arg) (b : Bool) : Decidable (good f s a b) := by
  unfold good
  infer_instance

def compute (op : Bin) (x y : Int) : Int :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .eq => if x = y then 1 else 0
  | .ne => if x ≠ y then 1 else 0
  | .lt => if x < y then 1 else 0
  | .le => if x ≤ y then 1 else 0
  | .gt => if x > y then 1 else 0
  | .ge => if x ≥ y then 1 else 0

def outputKind : Bin → Bool
  | .add | .sub | .mul => false
  | _ => true

def inputKind (f : Proc) (a : Arg) : Bin → Bool
  | .eq | .ne => (argKind f a).getD false
  | _ => false

def eval (s : State) (r : Option Int) : Formula → Int
  | .reg i => (s i).getD 0
  | .result => r.getD 0
  | .num n => n
  | .binary op l h => compute op (eval s r l) (eval s r h)
  | .both l h => if eval s r l = 1 ∧ eval s r h = 1 then 1 else 0

def defined (s : State) (r : Option Int) : Formula → Prop
  | .reg i => (s i).isSome = true ∧ wf ((s i).getD 0)
  | .result => r.isSome = true ∧ wf (r.getD 0)
  | .num _ => True
  | .binary _ l h | .both l h => defined s r l ∧ defined s r h

def holds (s : State) (r : Option Int) (q : Formula) := defined s r q ∧ eval s r q = 1

def clauses (s : State) (r : Option Int) (qs : List Formula) : Prop :=
  ∀ q ∈ qs, holds s r q

def pre (f : Proc) (s : State) : Prop :=
  ∃ xs, s = initial xs ∧ xs.length = f.arity ∧ (∀ x ∈ xs, wf x) ∧ clauses s none f.requires

def post (f : Proc) (s : State) (v : Int) := wf v ∧ clauses s (some v) f.ensures

def inv (qs : List Formula) (rank : Formula) (s : State) : Prop :=
  clauses s none qs ∧ defined s none rank

-- Rules 2 constrains the old value at a back edge or recursive call.
-- A last step from zero to a negative value is valid. The extra unit
-- distinguishes a zero rank from every possible negative final rank.
theorem descent_iff (a b : Int) :
    (a + 1).toNat < (b + 1).toNat ↔ 0 ≤ b ∧ a < b := by omega

def order (rank : Formula) : Order State :=
  measureOrder fun s => (eval s none rank + 1).toNat

def actual (s : State) (args : List Arg) := initial (args.map (read s))

def putOK (f : Proc) (s : State) (dst : Nat) (a : Arg) :=
  kind f dst = argKind f a ∧ good f s a ((argKind f a).getD false)

def binaryInputs (f : Proc) (s : State) (dst : Nat) (op : Bin) (a b : Arg) :=
  kind f dst = some (outputKind op) ∧
    good f s a (inputKind f a op) ∧ good f s b (inputKind f a op)

def binaryOK (f : Proc) (s : State) (dst : Nat) (op : Bin) (a b : Arg) :=
  binaryInputs f s dst op a b ∧ fits (outputKind op) (compute op (read s a) (read s b))

def callOK (f : Proc) (s : State) (dst : Nat) (args : List Arg) :=
  kind f dst = some false ∧ ∀ a ∈ args, good f s a false

instance (f : Proc) (s : State) (dst : Nat) (a : Arg) : Decidable (putOK f s dst a) := by
  unfold putOK
  infer_instance

instance (f : Proc) (s : State) (dst : Nat) (op : Bin) (a b : Arg) :
    Decidable (binaryInputs f s dst op a b) := by
  unfold binaryInputs
  infer_instance

instance (f : Proc) (s : State) (dst : Nat) (args : List Arg) :
    Decidable (callOK f s dst args) := by
  unfold callOK
  infer_instance

private def guardAt (id site : Nat) (test : State → Bool) (body : Code State Int)
    (why : String := "invalid-frame") : Code State Int :=
  .branch test body (.abort ⟨id,site,why,1⟩)

private def write (dst : Nat) (value : State → Int) : Code State Int :=
  .act (.checked fun s => .ok (set s dst (value s)))

def choose (id site : Nat) (f : Proc) (test : Arg) (yes no : Code State Int) : Code State Int :=
  guardAt id site (fun s => decide (good f s test true))
    (.branch (fun s => decide (read s test = 1)) yes no)

def code (ds : Table) (id : Nat) (f : Proc) : Stmt → Code State Int
  | .skip => .skip
  | .seq a b => .seq (code ds id f a) (code ds id f b)
  | .put site dst a => guardAt id site (fun s => decide (putOK f s dst a))
      (write dst (fun s => read s a))
  | .binary site dst op a b =>
    let val := fun s => compute op (read s a) (read s b)
    guardAt id site (fun s => decide (binaryInputs f s dst op a b))
      (guardAt id site (fun s => decide (fits (outputKind op) (val s))) (write dst val) "overflow")
  | .check _ q => .check fun s => holds s none q
  | .branch site test yes no => choose id site f test (code ds id f yes) (code ds id f no)
  | .loop site head test qs rank body =>
    .loop (inv qs rank) (order rank)
      (.seq (code ds id f head) (choose id site f test (code ds id f body) (.brk 0)))
  | .brk _ d => .brk d
  | .cont _ d => .cont d
  | .ret site a =>
    guardAt id site (fun s => decide (good f s a false)) (.ret fun s => read s a)
  | .call site dst j args =>
    match ds[j]? with
    | some (.proc g) =>
      guardAt id site (fun s => decide (callOK f s dst args ∧ args.length = g.arity))
        (.call j (fun s => actual s args) (fun s _ v => set s dst v))
    | _ => .abort ⟨id,site,"invalid-callee",1⟩

def function (ds : Table) (id : Nat) (f : Proc) : Function State Int where
  body := code ds id f f.body
  pre := pre f
  post s _ v := post f s v
  total := true

def callHeight (f : Proc) (s : State) : Nat :=
  match f.rank with
  | some q => (eval s none q + 1).toNat
  | none => 0

private def level (ds : Table) (frame : Nat × State) : Nat :=
  match ds[frame.1]? with
  | some (.proc f) => callHeight f frame.2
  | _ => 0

-- A lower call-graph priority resets the measure. Within one procedure,
-- compare entry snapshots with the same order used for a loop edge.
def below (ds : Table) (child caller : Nat × State) :=
  priority ds child.1 < priority ds caller.1 ∨
    (child.1 = caller.1 ∧ level ds child < level ds caller)

theorem below_wf (ds : Table) : WellFounded (below ds) := by
  apply WellFounded.intro
  rintro ⟨i,s⟩
  generalize order : priority ds i = n
  induction n using Nat.strongRecOn generalizing i s with
  | ind n prev =>
    generalize eq : level ds (i,s) = k
    induction k using Nat.strongRecOn generalizing s with
    | ind k earlier =>
      constructor
      rintro ⟨j,t⟩ (lt | ⟨same,lt⟩)
      · change priority ds j < priority ds i at lt
        exact prev _ (order ▸ lt) j t rfl
      · change j = i at same
        subst j
        exact earlier _ (eq ▸ lt) t rfl

theorem self_below {ds : Table} {i : Nat} {f : Proc} {s t : State}
    (atI : ds[i]? = some (.proc f)) :
    below ds (i,t) (i,s) ↔ callHeight f t < callHeight f s := by
  simp [below,level,atI]

-- The only decoded entry shape is an empty main returning unit. Its
-- sentinel cannot be used as a procedure result. External records cannot
-- be called by this projection.
def program (ds : Table) : Program State Int where
  lookup id := match ds[id]? with
    | some (.proc f) => function ds id f
    | some .entry => ⟨.ret (fun _ => 0), (· = initial []), fun _ _ v => v = 0, true⟩
    | _ => ⟨.abort ⟨id,0,"invalid-entry",1⟩,fun _ => False,fun _ _ _ => False,true⟩
  order := ⟨below ds,below_wf ds⟩

variable {ds : Table} {f g : Proc} {id site dst j : Nat} {a b : Arg} {op : Bin}
    {caller : Nat × State} {Q : Post State Int} {s : State} {args : List Arg}

theorem lookup (target : ds[id]? = some (.proc f)) :
    (program ds).lookup id = function ds id f := by simp [program, target]

theorem total (ds : Table) (id : Nat) : ((program ds).lookup id).total = true := by
  simp only [program]
  split <;> rfl

private theorem wp_guard {test : State → Bool} {c : Code State Int} {why : String} :
    wp (program ds) caller (guardAt id site test c why) Q s ↔
      test s = true ∧ wp (program ds) caller c Q s := by
  cases t : test s <;> simp [guardAt,wp,t]

private theorem wp_write {value : State → Int} :
    wp (program ds) caller (write dst value) Q s ↔ Q (set s dst (value s)) .next := by
  simp [write,wp,Op.checked]

theorem wp_put :
    wp (program ds) caller (code ds id f (.put site dst a)) Q s ↔
      putOK f s dst a ∧ Q (set s dst (read s a)) .next := by
  rw [code,wp_guard,decide_eq_true_iff,wp_write]

theorem wp_binary :
    wp (program ds) caller (code ds id f (.binary site dst op a b)) Q s ↔
      binaryOK f s dst op a b ∧ Q (set s dst (compute op (read s a) (read s b))) .next := by
  simp only [code,wp_guard,wp_write,decide_eq_true_iff,binaryOK,and_assoc]

theorem wp_ret :
    wp (program ds) caller (code ds id f (.ret site a)) Q s ↔
      good f s a false ∧ Q s (.ret (read s a)) := by
  rw [code,wp_guard,decide_eq_true_iff,wp]

theorem wp_check {q : Formula} :
    wp (program ds) caller (code ds id f (.check site q)) Q s ↔
      holds s none q ∧ Q s .next := by rfl

theorem wp_seq {left right : Stmt} :
    wp (program ds) caller (code ds id f (.seq left right)) Q s ↔
      wp (program ds) caller (code ds id f left)
        (thenPost (wp (program ds) caller (code ds id f right) Q) Q) s := by rfl

private theorem wp_choose {yes no : Code State Int} :
    wp (program ds) caller (choose id site f a yes no) Q s ↔
      good f s a true ∧ (read s a = 1 → wp (program ds) caller yes Q s) ∧
        (read s a ≠ 1 → wp (program ds) caller no Q s) := by
  rw [choose,wp_guard,decide_eq_true_iff,wp]
  simp

theorem wp_branch {yes no : Stmt} :
    wp (program ds) caller (code ds id f (.branch site a yes no)) Q s ↔
      good f s a true ∧ (read s a = 1 → wp (program ds) caller (code ds id f yes) Q s) ∧
        (read s a ≠ 1 → wp (program ds) caller (code ds id f no) Q s) :=
  wp_choose

theorem wp_call (target : ds[j]? = some (.proc g)) :
    wp (program ds) caller (code ds id f (.call site dst j args)) Q s ↔
      callOK f s dst args ∧ args.length = g.arity ∧ pre g (actual s args) ∧
      below ds (j,actual s args) caller ∧
      ∀ v, post g (actual s args) v → Q (set s dst v) .next := by
  rw [code,target]
  simp only [wp_guard,decide_eq_true_iff,wp,total,lookup target,function,
    and_assoc,true_and,forall_const]
  rfl

theorem wp_skip : wp (program ds) caller (code ds id f .skip) Q s ↔ Q s .next := by rfl

theorem wp_cont {depth : Nat} :
    wp (program ds) caller (code ds id f (.cont site depth)) Q s ↔ Q s (.cont depth) := by rfl

theorem wp_brk {depth : Nat} :
    wp (program ds) caller (code ds id f (.brk site depth)) Q s ↔ Q s (.brk depth) := by rfl

def nextRound (qs : List Formula) (rank : Formula) (u : State) (q : Post State Int) :=
  loopPost true (inv qs rank) (order rank) u q

theorem wp_loop {head body : Stmt} {qs : List Formula} {rank : Formula} :
    wp (program ds) caller (code ds id f (.loop site head a qs rank body)) Q s ↔
      inv qs rank s ∧ ∀ u, inv qs rank u →
        wp (program ds) caller (code ds id f head)
          (thenPost (fun t => good f t a true ∧
            (read t a = 1 → wp (program ds) caller (code ds id f body) (nextRound qs rank u Q) t) ∧
            (read t a ≠ 1 → Q t .next)) (nextRound qs rank u Q)) u := by
  rw [code,wp,total]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro _
  have tail : wp (program ds) caller (choose id site f a (code ds id f body) (.brk 0))
      (loopPost true (inv qs rank) (order rank) u Q) =
      (fun t => good f t a true ∧
        (read t a = 1 → wp (program ds) caller (code ds id f body) (nextRound qs rank u Q) t) ∧
        (read t a ≠ 1 → Q t .next)) := by
    funext t
    apply propext
    rw [wp_choose,wp]
    rfl
  rw [wp,tail]
  rfl

theorem next_iff {qs : List Formula} {rank : Formula} {t : State} :
    nextRound qs rank s Q t .next ↔
      inv qs rank t ∧ (eval t none rank + 1).toNat < (eval s none rank + 1).toNat := by
  exact ⟨fun h => ⟨h.1,h.2 rfl⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩

theorem pre_one (arity : f.arity = 1) :
    pre f s ↔ ∃ x, s = initial [x] ∧ wf x ∧ clauses s none f.requires := by
  constructor
  · rintro ⟨xs,eq,len,bounds,req⟩
    rw [arity] at len
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨x,eq,bounds x List.mem_cons_self,req⟩
  · rintro ⟨x,eq,bounds,req⟩
    exact ⟨[x],eq,arity.symm,by simpa using bounds,req⟩

theorem pre_two (arity : f.arity = 2) :
    pre f s ↔ ∃ x y, s = initial [x,y] ∧ wf x ∧ wf y ∧ clauses s none f.requires := by
  constructor
  · rintro ⟨xs,eq,len,bounds,req⟩
    rw [arity] at len
    cases xs with
    | nil => contradiction
    | cons x tail =>
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj len)
      exact ⟨x,y,eq,bounds x (by simp),bounds y (by simp),req⟩
  · rintro ⟨x,y,eq,hx,hy,req⟩
    refine ⟨[x,y],eq,arity.symm,?_,req⟩
    intro z mem
    simp at mem
    rcases mem with rfl | rfl <;> assumption

theorem inv_reg_le {i k : Nat} :
    inv [.binary .le (.reg i) (.num k)] (.reg i) s ↔
      ∃ x, s i = some x ∧ wf x ∧ x ≤ (k : Int) := by
  cases h : s i <;> simp [inv,clauses,holds,defined,eval,compute,h,wf]
  omega

-- Neither an absent register nor an overflowing arithmetic operation
-- can silently use a default value and complete its instruction.
theorem missing_read {i : Nat} (missing : s i = none) :
    Run (program ds) (code ds id f (.ret site (.reg i))) s s
      (.fault ⟨id,site,"invalid-frame",1⟩) True := by
  have bad : ¬ good f s (.reg i) false := by simp [good,initialized,missing]
  exact .no (decide_eq_false bad) .abort

theorem overflow (valid : binaryInputs f s dst op a b)
    (bad : ¬ fits (outputKind op) (compute op (read s a) (read s b))) :
    Run (program ds) (code ds id f (.binary site dst op a b)) s s
      (.fault ⟨id,site,"overflow",1⟩) True :=
  .yes (decide_eq_true valid) (.no (decide_eq_false bad) .abort)

end Makoto.S1.Bridge
