import DataGoalPlace

/-! Statements with one successor. Their claims cover every fault, and the
    next store has the next symbolic state. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {p : Program} {f : Func} {ρ : Valuation} {σ τ : Sym} {s t u : Store} {n m l : Nat} {ty : Ty}
variable {a b : Term} {d : Image} {v w x y : Value} {o : Operand} {it : IntTy} {i j r : Int} {op : BinOp}
variable {e : Fault} {k : Option Nat} {vers vers' : List Nat} {claims : List (Class × Term)} {os : List Operand}

theorem claimed (va : a.val p ρ = .int i) (vb : b.val p ρ = .int j) (known : ∀ c, k = some c → j = c)
    (count : shifts op = true → 0 ≤ j) (real : Static.Named e)
    (bad : Violates (Data.signed it) (Data.bits it) op i j e) :
    ∃ c ∈ (infixTerm op it a b k).1, ¬c.2.holds p ρ := by
  have known : ∀ c, k = some c → (b.val p ρ).num = c := by rw [vb]; exact known
  cases e <;> simp only [Violates] at bad
  case overflow =>
    rcases bad with ⟨rfl,bad⟩ | ⟨rfl,bad⟩ | ⟨rfl,bad⟩ | ⟨rfl,_,_,bad⟩
    case inr.inr.inr =>
      refine ⟨_,.tail _ (.head _),?_⟩
      rw [rangeHolds,wordVal known (by simp),va,vb,Static.inType]
      exact bad
    all_goals
      refine ⟨_,.head _,?_⟩
      rw [rangeHolds,Static.inType]
      simpa [numeric,va,vb] using bad
  case divZero =>
    obtain ⟨which,bad⟩ := bad
    have : ¬(if Data.signed it then (b.ne (.int 0)).and (.not ((a.eq (.int (Goal.low it))).and (b.eq (.int (-1)))))
        else b.ne (.int 0)).holds p ρ := by
      cases it <;> simp [va,vb,Data.signed,low,Data.bits] at bad ⊢ <;> omega
    rcases which with rfl | rfl <;> exact ⟨_,.head _,this⟩
  case shift =>
    obtain ⟨which,bad⟩ := bad
    have pos := count which
    have : ¬(b.lt (.int (Data.bits it))).holds p ρ := by simp only [Term.holdsLt,vb,Term.valInt,Image.numInt]; omega
    cases op <;> simp only [shifts,Bool.false_eq_true] at which <;> exact ⟨_,.head _,this⟩
  case invalid => exact (real.1 rfl).elim

theorem worth (va : a.val p ρ = .int i) (vb : b.val p ρ = .int j) (known : ∀ c, k = some c → j = c)
    (range : Data.inRange it i = true) (ok : arith (Data.signed it) (Data.bits it) op i j = .ok r) :
    (infixTerm op it a b k).2.val p ρ = .int r := by
  have known : ∀ c, k = some c → (b.val p ρ).num = c := by rw [vb]; exact known
  have positive : Data.signed it = false → 0 ≤ i := by
    intro no; rw [Static.inType] at range; simp only [Fits,no,Bool.false_eq_true,if_false] at range; exact range.1
  cases op <;> simp only [arith,exactOk,countedOk,dividedOk,Except.ok.injEq,reduceCtorEq] at ok
  case Add | Sub | Mul => obtain ⟨_,rfl⟩ := ok; simp [infixTerm,numeric,va,vb]
  case Div =>
    obtain ⟨_,rfl⟩ := ok
    simp only [infixTerm,Term.valBin,va,vb,Image.numInt]
    split
    · rfl
    · rename_i no; simp only [numeric]; rw [Int.tdiv_eq_ediv_of_nonneg (positive (by simpa using no))]
  case Rem =>
    obtain ⟨_,rfl⟩ := ok
    simp only [infixTerm,Term.valBin,va,vb,Image.numInt]
    split
    · rfl
    · rename_i no; simp only [numeric]; rw [Int.tmod_eq_emod_of_nonneg (positive (by simpa using no))]
  case Shl => obtain ⟨_,_,rfl⟩ := ok; simp only [infixTerm]; rw [wordVal known (by simp),va,vb]; rfl
  case ShlWrap | Shr => obtain ⟨_,rfl⟩ := ok; simp only [infixTerm]; rw [wordVal known (by simp),va,vb]; rfl
  all_goals subst ok; simp only [infixTerm]; rw [wordVal known (by simp),va,vb]; rfl

/-- An operand yields a complete value of its type. -/
theorem readHas (shape : typed p f s = true) (below : Below t s) (known : tyOf f o = some ty)
    (read : readOperand t o = some (v,u)) : Static.Has p false ty v := by
  cases o with
  | Const c =>
    simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
    obtain ⟨x,ok,eq⟩ := read
    cases eq
    cases c <;> simp only [tyOf,Option.some.injEq,reduceCtorEq] at known <;> subst known
    · cases ok; exact .unit
    · cases ok; exact .bit
    · simp only [constant,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨_,_,_,range,rfl⟩ := ok
      exact .number range
  | Copy l | Move l =>
    have slot : t.locals[l]? = some v ∧ v.live = true := by
      simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at read
      obtain ⟨_,got,_,_,eq⟩ := read
      cases eq
      exact loadSlot got
    simp only [tyOf,Option.map_eq_some_iff] at known
    obtain ⟨c,decl,rfl⟩ := known
    exact Static.complete (slotHas shape (below l _ slot.1 (full slot.2)) decl) slot.2

/-- The term of an operand has a value of its carrier. -/
theorem readFits (h : Sim p f ρ σ.cur s) (term : operand σ o = some a) (known : tyOf f o = some ty) :
    ∃ m, Fit p m ty (a.val p ρ) := by
  cases o with
  | Const c =>
    cases c with
    | Unit => cases term; cases known; exact ⟨false,.unit⟩
    | Bool q => cases term; cases known; cases q <;> exact ⟨false,.bool⟩
    | Int i t =>
      cases known
      simp only [operand,literalOf,Option.map_eq_some_iff] at term
      obtain ⟨n,_,rfl⟩ := term
      exact ⟨false,.int fun no => by cases no⟩
    | Bytes => contradiction
  | Copy l | Move l =>
    simp only [tyOf,Option.map_eq_some_iff] at known
    obtain ⟨c,decl,rfl⟩ := known
    obtain ⟨c',_,decl',_,fit,_⟩ := h l a term
    rw [decl] at decl'; cases decl'
    exact ⟨true,fit⟩

theorem equals {m : Bool} (one : Sees (a.val p ρ) x) (two : Sees (b.val p ρ) y) (hx : Static.Has p false ty x)
    (hy : Static.Has p false ty y) (nx : x.owners = []) (ny : y.owners = []) (fit : Fit p m ty (a.val p ρ)) :
    a.val p ρ = b.val p ρ ↔ x = y := by
  rw [seesImage one (Static.hasLive hx)] at fit ⊢
  rw [seesImage two (Static.hasLive hy)]
  exact ⟨imageOne hx hy nx ny fit,fun eq => by rw [eq]⟩

theorem ownNothing (which : op = .Eq ∨ op = .Ne) (ok : Full.binary op x y = .ok v) : x.owners = [] ∧ y.owners = [] := by
  simp only [Full.binary,if_pos which,bindOk,reqOk,Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨_,⟨⟨_,h⟩,h'⟩,_⟩ := ok
  exact ⟨h,h'⟩

/-- A comparison that succeeds. -/
theorem comparison' {o' : Op} {P : Prop} [Decidable P] (which : (infixTerm op it a b k) = ([],.test false (.bin o' a b)))
    (same : (Term.bin o' a b).holds p ρ ↔ P) : Sees ((infixTerm op it a b k).2.val p ρ) (bit (decide P)) := by
  rw [which]
  simp only [Term.valTest]
  have : judged ((Term.bin o' a b).holds p ρ) = .bool (decide P) := by
    unfold judged; congr 1; congr 1; simp [same]
  rw [this]
  exact scalar rfl

/-- Operands read in order. Their terms come from the state before them. -/
theorem readsSee {os : List Operand} {ts : List Term} {τ : Sym} {vs : List Value} (h : Sim p f ρ σ.cur s)
    (known : os.mapM (operand σ) = some ts) (here : Sim p f ρ τ.cur t) (below : Below t s)
    (read : readAll t os = some (vs,u)) : ts.length = vs.length ∧
      (∀ (i : Nat) a v, ts[i]? = some a → vs[i]? = some v → Sees (a.val p ρ) v) ∧
      Sim p f ρ (τ.moved os).cur u ∧ Below u s := by
  induction os generalizing ts vs t τ with
  | nil =>
    simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at known
    simp only [readAll,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨rfl,rfl⟩ := read
    subst known
    exact ⟨rfl,by simp,here,below⟩
  | cons o os ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at known
    obtain ⟨a,one,ts,rest,rfl⟩ := known
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨⟨v,w⟩,first,⟨vs,u'⟩,more,rfl,rfl⟩ := read
    obtain ⟨sim,less⟩ := readMoves here first
    obtain ⟨len,all,moves,below'⟩ := ih (τ := τ.moved [o]) rest sim (fun l v at' full => below l v (less l v at' full) full) more
    refine ⟨by simp [len],fun i a v at' at'' => ?_,?_,below'⟩
    · cases i with
      | zero => simp at at' at''; subst at' at''; exact (readSees h one below first).1
      | succ i => exact all i a v (by simpa using at') (by simpa using at'')
    · have : τ.moved (o::os) = (τ.moved [o]).moved os := by cases o <;> rfl
      rw [this]; exact moves

theorem literalSees {ts : List Term} {vs : List Value} {la : Label} {ka : Kind} (same : label ka = some la)
    (len : ts.length = vs.length) (all : ∀ (i : Nat) a v, ts[i]? = some a → vs[i]? = some v → Sees (a.val p ρ) v) :
    Sees ((Term.node ty la (chain ts)).val p ρ) (.node ka vs) := by
  rw [Term.valNode,chainVal]
  refine .node same (by simpa using len) fun i d v at' at'' => ?_
  rw [List.getElem?_map] at at'
  cases here : ts[i]? with
  | none => simp [here] at at'
  | some a => rw [here] at at'; cases at'; exact all i a v here at''

theorem tagSees {j : Nat} {c : Term} (tag : tagTerm ty b = some c) (typed : Static.Has p true ty x) (seen : Sees d x) (which : tagOf x = some j) :
    tagged ty d = j ∧ ∀ k, variantsOf p ty = some k → j < k := by
  cases typed with
  | none => obtain ⟨_,rfl,_⟩ := seesNode rfl seen; cases which; exact ⟨rfl,by simp [variantsOf]⟩
  | some => obtain ⟨_,rfl,_⟩ := seesNode rfl seen; cases which; exact ⟨rfl,by simp [variantsOf]⟩
  | variant found low =>
    obtain ⟨_,rfl,_⟩ := seesNode rfl seen; cases which
    exact ⟨rfl,by simp only [variantsOf,found,Option.some.injEq,forall_eq']; exact low⟩
  | refined => simp [tagTerm] at tag
  | _ => simp [tagOf] at which

section
variable {l' r' : Operand} (h : Sim p f ρ σ.cur s) (shape : typed p f s = true)
include h shape

theorem infixes (ol : operand σ l' = some a) (or' : operand σ r' = some b) 
    (types : comparing op = true → ∃ ty, tyOf f l' = some ty ∧ tyOf f r' = some ty)
    (kind : kindOf f op l' = some it)
    (one : readOperand s l' = some (x,t)) (two : readOperand t r' = some (y,u)) :
    (∀ e, Full.binary op x y = .error e → Static.Named e → ∃ c ∈ (infixTerm op it a b (countOf it r')).1, ¬c.2.holds p ρ) ∧
    ∀ v, Full.binary op x y = .ok v → Sees ((infixTerm op it a b (countOf it r')).2.val p ρ) v := by
  have below := (readMoves (σ := σ) h one).2
  obtain ⟨sa,_⟩ := readSees h ol .refl one
  obtain ⟨sb,_⟩ := readSees h or' below two
  have counted : ∀ {j : Int} {ty : IntTy}, y = number j ty → ∀ c, countOf it r' = some c → j = c := by
    rintro j ty rfl c known
    unfold countOf at known
    split at known <;> try contradiction
    simp only [readOperand,constant,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
      Option.some.injEq] at two
    obtain ⟨_,⟨i',int,_,_,rfl⟩,eq⟩ := two
    cases eq
    simp only [count,int,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Option.some.injEq] at known
    obtain ⟨_,rfl,_,low,rfl⟩ := known
    omega
  constructor
  · intro e bad real
    obtain ⟨i,j,ty,rfl,rfl,broke⟩ := (binaryRaises real.1).mp bad
    have plain : comparing op = false := by
      cases op <;> first | rfl | (cases e <;> simp [Violates,shifts] at broke; exact (real.1 rfl).elim)
    simp only [kindOf,plain,Bool.false_eq_true,if_false] at kind
    obtain ⟨rfl,_⟩ := readNumber shape .refl kind one
    refine claimed (seesNumber sa) (seesNumber sb) (counted rfl) (fun which => ?_) real broke
    simp only [partner,which,if_true] at two
    have range : Data.inRange .U32 j = true := by
      cases r' with
      | Const c =>
        have : ∃ ty, tyOf f (.Const c) = some ty := by
          cases c <;> first | exact ⟨_,rfl⟩ | simp [readOperand,constant] at two
        obtain ⟨_,type⟩ := this
        exact ranged (readHas shape below type two) rfl
      | Copy l | Move l =>
        obtain ⟨c,_,decl,_⟩ := h l _ or'
        exact ranged (readHas (o := .Copy l) shape below (ty := c.ty) (by simp [tyOf,decl]) (by
          simp only [readOperand,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,
            Static.guarded] at two ⊢
          first
          | exact two
          | (obtain ⟨x,got,_,_,eq⟩ := two; cases eq; exact ⟨_,got,⟨⟩,by simp [number,Value.owners,Kind.owns],rfl⟩))) rfl
    rw [Static.inType] at range
    simpa [Fits,Data.signed] using range.1
  · intro v ok
    by_cases cmp : op = .Eq ∨ op = .Ne
    · have own := ownNothing cmp ok
      obtain ⟨ty,tl,tr⟩ := types (by rcases cmp with rfl | rfl <;> rfl)
      obtain ⟨_,fit⟩ := readFits h ol tl
      have eq := equals sa sb (readHas shape .refl tl one) (readHas shape below tr two) own.1 own.2 fit
      rcases cmp with rfl | rfl
      · rw [equality ok]; exact comparison' rfl eq
      · rw [inequality ok]; exact comparison' rfl (not_congr eq)
    · have plain : comparing op = false := by cases op <;> simp_all [comparing]
      simp only [kindOf,plain,Bool.false_eq_true,if_false] at kind
      simp only [Full.binary,if_neg cmp] at ok
      split at ok <;> try contradiction
      rename_i i t1 _
      split at ok <;> try contradiction
      rename_i j t2 _
      obtain ⟨rfl,range⟩ := readNumber shape .refl kind one
      simp only [bindOk,reqOk] at ok
      obtain ⟨_,_,ok⟩ := ok
      have va := seesNumber sa
      have vb := seesNumber sb
      split at ok
      · rename_i q cmp'
        rw [pureOk] at ok
        subst ok
        cases op <;> simp only [Full.ordered,Option.some.injEq,reduceCtorEq] at cmp' <;> subst cmp' <;>
          exact comparison' rfl (by simp [va,vb])
      · simp only [bindOk,pureOk] at ok
        obtain ⟨r,ok,rfl⟩ := ok
        rw [worth va vb (counted rfl) range ok]
        exact scalar rfl

/-- The claims of a right-hand side cover its faults, and its term denotes
    its value. A tag is below the number of variants. -/
theorem rights {rv : Rvalue} {dst : Ty} (known : rvalue p f σ dst rv = some (claims,a,os)) :
    (∀ e, compute s rv = .error e → Static.Named e → ∃ c ∈ claims, ¬c.2.holds p ρ) ∧
    ∀ v t, compute s rv = .ok (v,t) → Sees (a.val p ρ) v ∧ Sim p f ρ (σ.moved os).cur t ∧
      ∀ k, tagLimit p f σ rv = some (some k) → ∃ j : Nat, v = number j .U32 ∧ j < k := by
  have quiet : Raises s rv = (fun _ => False) → claims = [] → ∀ e, compute s rv = .error e → Static.Named e →
      ∃ c ∈ claims, ¬c.2.holds p ρ := fun none _ e bad real => by
    have := (computeRaises real.1).mp bad
    rw [none] at this; exact this.elim
  cases rv <;> simp only [rvalue,literalTerm,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,reduceCtorEq] at known
  case Use o =>
    obtain ⟨_,ok,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,mustOk] at read
    exact ⟨(readSees h ok .refl read).1,(readMoves h read).1,by simp [tagLimit]⟩
  case Load q =>
    obtain ⟨_,ok,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,bindOk,mustOk,reqOk,pureOk] at read
    obtain ⟨x,got,_,_,eq⟩ := read
    cases eq
    simp only [load,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at got
    obtain ⟨o,found,_,_,rfl⟩ := got
    exact ⟨(placed h shape ok found).2.1,h,by simp [tagLimit]⟩
  case Len q =>
    obtain ⟨⟨ty,b⟩,ok,m,known,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,bindOk,mustOk,pureOk] at read
    obtain ⟨⟨root,path,k,xs,lo,hi⟩,found,read⟩ := read
    cases read
    obtain ⟨_,seen,_,row,low,high⟩ := placedRow h shape ok found
    dsimp only at seen row low high ⊢
    subst low high
    refine ⟨?_,h,by simp [tagLimit]⟩
    rw [lengthVal known row seen,Nat.sub_zero]
    exact scalar rfl
  case Struct i fs =>
    split at known <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known
    obtain ⟨ts,ok,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,bindOk,mustOk,pureOk] at read
    obtain ⟨⟨vs,u⟩,read,eq⟩ := read
    cases eq
    obtain ⟨len,all,moves,_⟩ := readsSee h ok h .refl read
    exact ⟨literalSees rfl len all,moves,by simp [tagLimit]⟩
  case Array fs =>
    split at known <;> simp only [if_true,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known
    obtain ⟨ts,ok,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,bindOk,mustOk,pureOk] at read
    obtain ⟨⟨vs,u⟩,read,eq⟩ := read
    cases eq
    obtain ⟨len,all,moves,_⟩ := readsSee h ok h .refl read
    exact ⟨literalSees rfl len all,moves,by simp [tagLimit]⟩
  case Variant i k fs =>
    split at known <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known
    obtain ⟨ts,ok,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,bindOk,mustOk,pureOk] at read
    obtain ⟨⟨vs,u⟩,read,eq⟩ := read
    cases eq
    obtain ⟨len,all,moves,_⟩ := readsSee h ok h .refl read
    exact ⟨literalSees rfl len all,moves,by simp [tagLimit]⟩
  case Repeat o n =>
    obtain ⟨b,ok,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,bindOk,mustOk,reqOk,pureOk] at read
    obtain ⟨⟨x,u⟩,read,_,_,eq⟩ := read
    cases eq
    refine ⟨?_,(readMoves h read).1,by simp [tagLimit]⟩
    rw [Term.valFill]
    refine .node rfl (by simp) fun i d v at' at'' => ?_
    rw [List.getElem?_replicate] at at' at''
    split at at' <;> simp_all
    subst at' at''
    exact (readSees h ok .refl read).1
  case Some o =>
    obtain ⟨b,ok,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,bindOk,mustOk,pureOk] at read
    obtain ⟨⟨x,u⟩,read,eq⟩ := read
    cases eq
    refine ⟨?_,(readMoves h read).1,by simp [tagLimit]⟩
    rw [show (Term.node dst .some (.cons b .nil)).val p ρ = .node .some [b.val p ρ] from rfl]
    refine .node rfl rfl fun i d v at' at'' => ?_
    cases i <;> simp at at' at''
    subst at' at''
    exact (readSees h ok .refl read).1
  case None =>
    split at known <;> simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known
    obtain ⟨rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,Except.ok.injEq] at read
    cases read
    exact ⟨scalar rfl,h,by simp [tagLimit]⟩
  case Tag q =>
    obtain ⟨⟨ty,b⟩,ok,c,tag,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute,bindOk,mustOk,pureOk] at read
    obtain ⟨o,found,j,which,eq⟩ := read
    cases eq
    obtain ⟨_,seen,typed⟩ := placed h shape ok found
    have index := tagSees tag typed seen which
    refine ⟨?_,h,fun k limit => ?_⟩
    · rw [tagVal tag,index.1]; exact scalar rfl
    · simp only [tagLimit,ok,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at limit
      obtain ⟨m,limit,rfl⟩ := limit
      exact ⟨j,rfl,index.2 m limit⟩
  case Unbox o =>
    obtain ⟨b,ok,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute] at read
    split at read <;> simp only [bindOk,mustOk,reduceCtorEq] at read
    obtain ⟨⟨x,u⟩,read,rest⟩ := read
    split at rest <;> simp only [pureOk,reduceCtorEq] at rest
    rename_i eq
    cases eq; cases rest
    exact ⟨seesBox (readSees h ok .refl read).1,(readMoves h read).1,by simp [tagLimit]⟩
  case Unpack o =>
    split at known <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known
    obtain ⟨b,ok,rfl,rfl,rfl⟩ := known
    refine ⟨quiet rfl rfl,fun v t read => ?_⟩
    simp only [compute] at read
    split at read <;> simp only [bindOk,mustOk,reduceCtorEq] at read
    obtain ⟨⟨x,u⟩,read,rest⟩ := read
    split at rest <;> simp only [pureOk,reduceCtorEq] at rest
    rename_i eq
    cases eq; cases rest
    obtain ⟨ds,eq,len,all⟩ := seesNode rfl (readSees h ok .refl read).1
    obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
    refine ⟨?_,(readMoves h read).1,by simp [tagLimit]⟩
    rw [Term.valField,eq]
    exact all 0 _ _ rfl rfl
  case Unary uop o =>
    obtain ⟨b,ok,known⟩ := known
    simp only [compute,bindError,bindOk,mustError,mustOk,pureError,pureOk]
    cases uop <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at known
    case Not =>
      obtain ⟨rfl,rfl,rfl⟩ := known
      refine ⟨fun e bad real => ?_,fun v t read => ?_⟩
      · rcases bad with ⟨_,rfl⟩ | ⟨_,_,bad | ⟨_,_,bad⟩⟩
        · exact (real.1 rfl).elim
        · obtain ⟨_,_,_,no,_⟩ := (unaryRaises real.1).mp bad; contradiction
        · exact bad.elim
      · obtain ⟨⟨x,t⟩,read,v,ok',eq⟩ := read
        cases eq
        refine ⟨?_,(readMoves h read).1,by simp [tagLimit]⟩
        have seen : Sees _ x := (readSees h ok .refl read).1
        change Full.unary _ x = _ at ok'
        unfold Full.unary at ok'
        split at ok'
        · simp only [if_true,Except.ok.injEq] at ok'
          subst ok'
          rename_i q
          simp only [Term.valBnot,seesBit seen]
          have flip : ∀ q : Bool, judged (¬(Image.bool q).yes) = .bool !q := by
            intro q; cases q <;> simp [judged,Image.yes]
          rw [flip]; exact scalar rfl
        · contradiction
        · contradiction
    case Neg =>
      obtain ⟨it,kind,rfl,rfl,rfl⟩ := known
      refine ⟨fun e bad real => ?_,fun v t read => ?_⟩
      · rcases bad with ⟨_,rfl⟩ | ⟨⟨x,t⟩,read,bad | ⟨_,_,bad⟩⟩
        · exact (real.1 rfl).elim
        · obtain ⟨n,ty,rfl,_,sg,rfl,out⟩ := (unaryRaises real.1).mp bad
          obtain ⟨rfl,_⟩ := readNumber shape .refl kind read
          refine ⟨_,.head _,?_⟩
          rw [rangeHolds,Static.inType]
          simpa [seesNumber (readSees h ok .refl read).1,sg] using out
        · exact bad.elim
      · obtain ⟨⟨x,t⟩,read,v,ok',eq⟩ := read
        cases eq
        refine ⟨?_,(readMoves h read).1,by simp [tagLimit]⟩
        have seen : Sees _ x := (readSees h ok .refl read).1
        change Full.unary _ x = _ at ok'
        unfold Full.unary at ok'
        split at ok'
        · simp at ok'
        · simp only at ok'
          split at ok' <;> try contradiction
          simp only [bindOk,exactOk,pureOk] at ok'
          obtain ⟨_,⟨_,rfl⟩,rfl⟩ := ok'
          rw [Term.valNeg,seesNumber seen]; exact scalar rfl
        · contradiction
    case BitNot =>
      obtain ⟨it,kind,rfl,rfl,rfl⟩ := known
      refine ⟨fun e bad real => ?_,fun v t read => ?_⟩
      · rcases bad with ⟨_,rfl⟩ | ⟨_,_,bad | ⟨_,_,bad⟩⟩
        · exact (real.1 rfl).elim
        · obtain ⟨_,_,_,no,_⟩ := (unaryRaises real.1).mp bad; contradiction
        · exact bad.elim
      · obtain ⟨⟨x,t⟩,read,v,ok',eq⟩ := read
        cases eq
        refine ⟨?_,(readMoves h read).1,by simp [tagLimit]⟩
        have seen : Sees _ x := (readSees h ok .refl read).1
        change Full.unary _ x = _ at ok'
        unfold Full.unary at ok'
        split at ok'
        · simp at ok'
        · simp only [Except.ok.injEq] at ok'
          subst ok'
          rename_i n ty
          obtain ⟨rfl,range⟩ := readNumber shape .refl kind read
          rw [Static.inType] at range
          rw [wordVal (by simp) (by simp),seesNumber seen]
          simp only [wordMean,Image.numInt]
          rw [← complementValue (by cases ty <;> decide) range]; exact scalar rfl
        · contradiction
  case Binary op l r =>
    obtain ⟨a',ol,b,or',_,types,it,kind,rfl,rfl,rfl⟩ := known
    have types : comparing op = true → ∃ ty, tyOf f l = some ty ∧ tyOf f r = some ty := by
      intro which
      rw [Static.guarded,which] at types
      simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at types
      obtain ⟨ty,eq⟩ := Option.isSome_iff_exists.mp types.1
      exact ⟨ty,eq,types.2 ▸ eq⟩
    simp only [compute,bindError,bindOk,mustError,mustOk,pureError,pureOk]
    refine ⟨fun e bad real => ?_,fun v t read => ?_⟩
    · rcases bad with ⟨_,rfl⟩ | ⟨⟨x,t⟩,one,⟨_,rfl⟩ | ⟨⟨y,u⟩,two,bad | ⟨_,_,bad⟩⟩⟩
      · exact (real.1 rfl).elim
      · exact (real.1 rfl).elim
      · exact (infixes h shape ol or' types kind one two).1 e bad real
      · exact bad.elim
    · obtain ⟨⟨x,t⟩,one,⟨y,u⟩,two,v,ok,eq⟩ := read
      cases eq
      refine ⟨(infixes h shape ol or' types kind one two).2 v ok,?_,by simp [tagLimit]⟩
      rw [movedTwo]
      exact (readMoves (readMoves h one).1 two).1
  case Cast o to wrapping =>
    obtain ⟨b,ok,known⟩ := known
    refine ⟨fun e bad real => ?_,fun v t read => ?_⟩
    · obtain raises := (computeRaises real.1).mp bad
      cases wrapping <;> simp only [Raises] at raises
      obtain ⟨n,ty,t,read,rfl,out⟩ := raises
      simp only [Bool.false_eq_true,if_false,Option.some.injEq,Prod.mk.injEq] at known
      obtain ⟨rfl,rfl,rfl⟩ := known
      refine ⟨_,.head _,?_⟩
      rw [rangeHolds,seesNumber (readSees h ok .refl read).1]
      simp only [Image.numInt,out]; simp
    · simp only [compute,bindOk,mustOk] at read
      obtain ⟨⟨x,t'⟩,read,rest⟩ := read
      split at rest <;> try contradiction
      rename_i n ty _ eq
      cases eq
      simp only [bindOk,convertOk,pureOk] at rest
      obtain ⟨r,conv,eq⟩ := rest
      cases eq
      have seen := seesNumber (readSees h ok .refl read).1
      have moves := (readMoves h read).1
      cases wrapping <;> simp only [Bool.false_eq_true,if_false,if_true,Option.some.injEq,Prod.mk.injEq] at known conv
      · obtain ⟨rfl,rfl,rfl⟩ := known
        obtain ⟨_,rfl⟩ := conv
        exact ⟨by rw [seen]; exact scalar rfl,moves,by simp [tagLimit]⟩
      · obtain ⟨rfl,rfl,rfl⟩ := known
        subst conv
        exact ⟨by rw [wrapVal,seen]; exact scalar rfl,moves,by simp [tagLimit]⟩
end

#print axioms claimed
#print axioms worth
#print axioms rights
end Makoto.S1.Raw.Full.Goal
