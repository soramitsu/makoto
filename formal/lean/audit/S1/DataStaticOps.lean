import DataStaticModel

/-! Operands and right-hand sides. In a store of the static state, a checked
    right-hand side yields a complete value of the expected type, or stops
    with a language fault. It is never ill formed. -/
namespace Makoto.S1.Raw.Full.Static
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Program} {f : Func} {st u : St} {s t : Store} {l i : Nat} {d : LocalDecl}
variable {v w x y : Value} {q : Place} {ty dst a : Ty} {o : Operand} {n : Int} {it : IntTy}

/-- The faults of the language: bounds, overflow, zero divisor, shift count,
    variant and unreachable. -/
def Named (e : Fault) : Prop := e ≠ .invalid ∧ e ≠ .trapped ∧ e ≠ .limit

theorem named {e : Fault} : Named e ↔ e ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable] := by
  cases e <;> simp [Named]

def Safe {α : Type} (x : X α) (P : α → Prop) : Prop :=
  match x with
  | .ok a => P a
  | .error e => Named e

theorem Safe.bind {α β : Type} {x : X α} {g : α → X β} {P : α → Prop} {Q : β → Prop} (one : Safe x P)
    (next : ∀ a, P a → Safe (g a) Q) : Safe (x >>= g) Q := by
  cases x with
  | error => exact one
  | ok a => exact next a one

theorem Safe.weaken {α : Type} {x : X α} {P Q : α → Prop} (one : Safe x P) (more : ∀ a, P a → Q a) :
    Safe x Q := by
  cases x with
  | error => exact one
  | ok a => exact more a one

theorem needed {α : Type} {x : Option α} {a : α} {P : α → Prop} (ok : x = some a) (good : P a) :
    Safe (must x) P := by rw [ok]; exact good

theorem grownStep {root n : Nat} {acc : List Nat} {k : Kind} {r : List Proj} (opens : Opens s root acc k n r i)
    (val : ∀ d, t.nat d = s.nat d) (more : ∀ e ∈ s.tickets, e ∈ t.tickets) : Opens t root acc k n r i := by
  unfold Opens at opens
  split at opens
  case h_5 => exact opensRow.mpr ⟨opens.1,(val _).trans opens.2.1,more _ opens.2.2⟩
  case h_6 =>
    obtain ⟨row,a,b,one,two,three,four,rest⟩ := opens
    exact opensRange.mpr ⟨row,a,b,(val _).trans one,(val _).trans two,more _ three,more _ four,rest⟩
  all_goals first | contradiction | exact opens

/-- Retired identities do not matter to the state. More checks do not either
    when no dropped part and no recorded place is indexed by their locals. -/
theorem grown {root : Nat} {acc pi : List Nat} {r : List Proj} (go : Walk s root acc v r pi x)
    (locals : t.locals = s.locals) (more : ∀ e ∈ s.tickets, e ∈ t.tickets) : Walk t root acc v r pi x := by
  induction go with
  | here => exact .here
  | step opens child _ ih =>
    exact .step (grownStep opens (fun d => by simp [Store.nat,locals]) more) child ih

theorem recorded {ids : List Nat} {extra : List Ticket} (m : Models p f st s)
    (free : ∀ e ∈ extra, (∀ h ∈ st.holes, mentions e.dst h.1.proj = false) ∧
      ∀ i ∈ st.index, mentions e.dst i.2.1.proj = false) :
    Models p f st {s with retired := ids, tickets := extra ++ s.tickets} := by
  have up : ∀ {root acc r pi} {v x : Value}, Walk s root acc v r pi x →
      Walk {s with retired := ids, tickets := extra ++ s.tickets} root acc v r pi x :=
    fun go => grown go rfl (by simp +contextual)
  constructor
  · exact m.size
  · exact m.typed
  · intro k v pi x whole at' seen gap
    obtain ⟨h,inside,root,rho,y,go,le⟩ := m.full k v pi x whole at' seen gap
    exact ⟨h,inside,root,rho,y,up go,le⟩
  · exact m.none
  · intro q v pi x inside at' go
    refine m.clean q v pi x inside at' (carried go fun d hit => ⟨rfl,fun r at'' => ?_⟩)
    simp only [List.mem_append]
    exact ⟨fun h => h.resolve_left fun e => by rw [← at'',(free r e).1 _ inside] at hit; contradiction,.inr⟩
  · intro q k inside
    obtain ⟨v,pi,x,at',go,tag⟩ := m.fact q k inside
    exact ⟨v,pi,x,at',up go,tag⟩
  · intro z q n inside
    obtain ⟨pi,k,way,marks,long⟩ := m.index z q n inside
    have more : ∀ e ∈ s.tickets, e ∈ extra ++ s.tickets := by simp +contextual
    refine ⟨pi,k,by rw [← way]; exact rerouted fun _ _ => rfl,?_,?_⟩
    · cases z <;> simp only [Marks] at marks ⊢
      case Index => obtain ⟨i,val,ticket,lt⟩ := marks; exact ⟨i,val,more _ ticket,lt⟩
      case Range => obtain ⟨a,b,one,two,t1,t2,rest⟩ := marks; exact ⟨a,b,one,two,more _ t1,more _ t2,rest⟩
    · cases n with
      | some => exact long
      | none =>
        intro v pi y at' go isRow
        refine long v pi y at' (carried go fun d hit => ⟨rfl,fun r at'' => ?_⟩) isRow
        simp only [List.mem_append]
        have free := fun e => (free r e).2 _ inside
        exact ⟨fun h => h.resolve_left fun e => by rw [← at'',free e] at hit; contradiction,.inr⟩

theorem retire {ids : List Nat} (m : Models p f st s) : Models p f st {s with retired := ids} :=
  recorded (extra := []) m (by simp)

/-! Shapes of complete values. -/

theorem isBit (good : Has p false .Bool v) : ∃ b, v = bit b := by
  cases good with
  | gap ok => contradiction
  | bit => exact ⟨_,rfl⟩

theorem isNumber (good : Has p false (.Int it) v) : ∃ n, v = number n it ∧ Data.inRange it n = true := by
  cases good with
  | gap ok => contradiction
  | number ok => exact ⟨_,rfl,ok⟩

theorem which {t : Ty} (ok : whichInt t = some it) : t = .Int it := by
  cases t <;> simp_all [whichInt]

theorem fullKind (good : Has p false ty v) : v.kind ≠ .hole := liveGet (pi := []) (hasLive good) rfl

theorem taggedBy {n : Nat} (known : variants p ty = some n) (good : Has p true ty v) (full : v.kind ≠ .hole) :
    ∃ j, tagOf v = some j ∧ j < n := by
  have view := (stripHas (n := 64)).mpr good
  unfold variants at known
  split at known <;> try contradiction
  · rename_i eq
    cases known
    rw [eq] at view
    cases view with
    | gap => simp [Value.kind] at full
    | none => exact ⟨0,rfl,by decide⟩
    | some => exact ⟨1,rfl,by decide⟩
  · rename_i eq
    split at known <;> try contradiction
    rename_i found
    cases known
    rw [eq] at view
    cases view with
    | gap => simp [Value.kind] at full
    | variant seen low _ _ =>
      rw [found] at seen; cases seen
      exact ⟨_,rfl,low⟩

theorem arrayKind (good : Has p false ty v) (shape : (∃ t n, ty = .Array t n) ∨ ∃ t, ty = .Slice t) :
    v.kind = .array := by
  cases good with
  | gap ok => contradiction
  | array | slice => rfl
  | _ => simp at shape

theorem related {flag : Bool} {m : Nat} (clean : free p flag m ty = true) (one : Has p false ty x)
    (two : Has p false ty y) : kin x.kind y.kind = true := by
  induction one generalizing y m with
  | gap ok => contradiction
  | refined found _ ih =>
    cases m with
    | zero => simp [free] at clean
    | succ m =>
      simp only [free,found] at clean
      cases two with
      | gap ok => contradiction
      | refined seen inner => rw [found] at seen; cases seen; exact ih clean inner
  | box | vec => cases m <;> simp [free] at clean
  | array => rw [arrayKind two (.inl ⟨_,_,rfl⟩)]; rfl
  | slice => rw [arrayKind two (.inr ⟨_,rfl⟩)]; rfl
  | _ =>
    cases two with
    | gap ok => contradiction
    | _ => simp [Value.kind,kin]

/-! Operands. -/

theorem loaded {root : Value} {pi : List Nat} (found : locate s q = some (root,pi,x)) (live : x.live = true) :
    load s q = some x := by simp [load,found,live,guard]

theorem fromRoot (m : Models p f st s) (decl : f.locals[l]? = some d) (safe : st.ready ⟨l,[]⟩ = true) :
    ∃ v, s.locals[l]? = some v ∧ load s ⟨l,[]⟩ = some v ∧ Has p false d.ty v := by
  have types : place p f st ⟨l,[]⟩ = some d.ty := by simp [place,decl,follow]
  obtain ⟨v,_,pi,x,at',_,go,found,_,good,_⟩ := complete' m types safe
  obtain ⟨rfl,rfl⟩ := sameWalk go .here rfl
  exact ⟨_,at',loaded found (hasLive good),good⟩

theorem constantOk {c : ConstVal} (ok : constantType c = some ty) : ∃ v, constant c = some v ∧ Has p false ty v := by
  cases c <;> simp only [constantType] at ok
  · cases ok; exact ⟨unit,rfl,.unit⟩
  · cases ok; exact ⟨_,rfl,.bit⟩
  · split at ok <;> try contradiction
    rename_i some'
    cases ok
    obtain ⟨v,eq⟩ := Option.isSome_iff_exists.mp some'
    refine ⟨v,eq,?_⟩
    simp only [constant,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨i,_,_,range,rfl⟩ := eq
    exact .number range
  · contradiction

theorem operandOk (m : Models p f st s) (ok : operand p f st o = some (ty,u)) :
    ∃ v t, readOperand s o = some (v,t) ∧ Has p false ty v ∧ Models p f u t := by
  cases o with
  | Const c =>
    simp only [operand,Option.map_eq_some_iff,Prod.mk.injEq] at ok
    obtain ⟨_,ok,rfl,rfl⟩ := ok
    obtain ⟨v,eq,good⟩ := constantOk ok
    exact ⟨v,s,by simp [readOperand,eq],good,m⟩
  | Copy l =>
    simp only [operand,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
    obtain ⟨d,decl,_,⟨safe,copy⟩,rfl,rfl⟩ := ok
    obtain ⟨v,_,read,good⟩ := fromRoot m decl safe
    exact ⟨v,s,by simp [readOperand,read,freeOwners copy good,guard],good,m⟩
  | Move l =>
    simp only [operand,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true] at ok
    obtain ⟨d,decl,_,⟨safe,_⟩,u',set',rfl,rfl⟩ := ok
    obtain ⟨v,at',read,good⟩ := fromRoot m decl safe
    have lt := (List.getElem?_eq_some_iff.mp at').choose
    obtain ⟨t,store⟩ : ∃ t, s.replace l empty = some t := ⟨_,by simp [Store.replace,lt,guard]; rfl⟩
    exact ⟨v,t,by simp [readOperand,read,store],good,
      setModels m set' decl store (.gap rfl) (by simp) fun _ => noHole⟩

theorem operandsOk {os : List Operand} {ts : List Ty} (m : Models p f st s)
    (ok : operands p f st os = some (ts,u)) : ∃ vs t, readAll s os = some (vs,t) ∧
      vs.length = ts.length ∧ ts.length = os.length ∧
      (∀ (k : Nat) v ty, vs[k]? = some v → ts[k]? = some ty → Has p false ty v) ∧ Models p f u t := by
  induction os generalizing st s ts with
  | nil => cases ok; exact ⟨[],s,rfl,rfl,rfl,by simp,m⟩
  | cons o os ih =>
    simp only [operands,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨⟨a,b⟩,one,⟨as,c⟩,rest,rfl,rfl⟩ := ok
    obtain ⟨v,t,read,good,m⟩ := operandOk m one
    obtain ⟨vs,r,reads,len,len',all,m⟩ := ih m rest
    refine ⟨v::vs,r,by simp [readAll,read,reads],by simp [len],by simp [len'],?_,m⟩
    intro k x ty at' at''
    cases k with
    | zero => simp at at' at''; subst at' at''; exact good
    | succ k => exact all k x ty (by simpa using at') (by simpa using at'')

/-! Integers. -/

theorem inType : Data.inRange it n = true ↔ Fits (Data.signed it) (Data.bits it) n := by rw [rangeEq]

theorem binaryOk {op : BinOp} {i j : Int} (no : ¬(op = .Eq ∨ op = .Ne)) (left : Data.inRange it i = true)
    (right : Data.inRange (partner op it) j = true) :
    Safe (binary op (number i it) (number j (partner op it)))
      (Has p false (if compares op then .Bool else .Int it)) := by
  by_cases plain : compares op = false
  · rw [binaryNumbers plain,if_pos rfl]
    simp only [plain,Bool.false_eq_true,if_false]
    cases calc' : arith (Data.signed it) (Data.bits it) op i j with
    | ok r =>
      refine .number (inType.mpr (arithFits (inType.mp left) (fun h => ?_) calc'))
      simpa [partner,h] using inType.mp right
    | error e =>
      have bad := faults.mp calc'
      refine ⟨?_,?_,?_⟩ <;> rintro rfl
      · simp [Violates,plain] at bad
      · exact bad
      · exact bad
  · have yes : compares op = true := by simpa using plain
    obtain ⟨b,eq⟩ : ∃ b, ordered op i j = some b := by
      cases eq : ordered op i j with
      | some b => exact ⟨b,rfl⟩
      | none =>
        rcases orderedNone.mp eq with h | h
        · exact absurd h plain
        · exact absurd h no
    have : partner op it = it := by cases op <;> simp_all [compares,partner,shifts]
    rw [this]
    have s : shifts op = false := by cases op <;> simp_all [compares,shifts]
    simp only [binary,number,if_neg no,eq,s,Bool.false_eq_true,if_false,yes,if_true,decide_true,require]
    exact .bit

theorem equalOk {op : BinOp} (yes : op = .Eq ∨ op = .Ne) (copy : copies p a = true) (one : Has p false a x)
    (two : Has p false a y) : Safe (binary op x y) (Has p false .Bool) := by
  simp only [binary,if_pos yes,related copy one two,freeOwners copy one,freeOwners copy two,
    List.isEmpty_nil,Bool.and_true,require,if_true]
  exact .bit

theorem unaryOk {op : UnOp} (good : Has p false ty x)
    (fine : match op with
      | .Not => ty = .Bool
      | .BitNot => ∃ i, ty = .Int i
      | .Neg => ∃ i, ty = .Int i ∧ Data.signed i = true) : Safe (unary op x) (Has p false ty) := by
  cases op
  · obtain ⟨i,rfl,sg⟩ := fine
    obtain ⟨n,rfl,range⟩ := isNumber good
    simp only [unary,number,sg,if_true]
    cases calc' : exact true (Data.bits i) (-n) with
    | ok r =>
      obtain ⟨fit,rfl⟩ := exactOk.mp calc'
      exact .number (inType.mpr (by rw [sg]; exact fit))
    | error e => obtain ⟨rfl,_⟩ := exactError.mp calc'; exact ⟨by simp,by simp,by simp⟩
  · subst fine
    obtain ⟨b,rfl⟩ := isBit good
    exact .bit
  · obtain ⟨i,rfl⟩ := fine
    obtain ⟨n,rfl,range⟩ := isNumber good
    exact .number (inType.mpr complementFits)

/-! Right-hand sides. -/

def Yields (p : Program) (f : Func) (u : St) (dst : Ty) (r : Value × Store) : Prop :=
  Has p false dst r.1 ∧ Models p f u r.2

theorem oneTyped {ts : List Ty} {vs : List Value} {t : Ty} (eq : ts = [t]) (len : vs.length = ts.length)
    (all : ∀ (k : Nat) v ty, vs[k]? = some v → ts[k]? = some ty → Has p false ty v) :
    ∃ v, vs = [v] ∧ Has p false t v := by
  subst eq
  match vs,len with
  | [v],_ => exact ⟨v,rfl,all 0 v t rfl rfl⟩

theorem rvalueOk {rv : Rvalue} (m : Models p f st s) (ok : rvalue p f st dst rv = some u) :
    Safe (compute s rv) (Yields p f u dst) := by
  cases rv <;> simp only [rvalue,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  case Use o =>
    obtain ⟨t,u',read,_,rfl,rfl⟩ := ok
    obtain ⟨v,r,read,good,m⟩ := operandOk m read
    exact needed read ⟨good,m⟩
  case Coerce o =>
    obtain ⟨t,u',read,_,⟨same,_⟩,rfl⟩ := ok
    obtain ⟨v,r,read,good,m⟩ := operandOk m read
    exact needed read ⟨(stripHas (n := 64)).mp (same ▸ (stripHas (n := 64)).mpr good),m⟩
  case Unary op o =>
    obtain ⟨t,u',read,_,rfl,ok⟩ := ok
    obtain ⟨v,r,read,good,m⟩ := operandOk m read
    refine Safe.bind (needed read (P := (· = (v,r))) rfl) ?_
    rintro _ rfl
    refine Safe.bind (unaryOk (op := op) good ?_) fun z fine => ⟨fine,?_⟩
    · cases op <;> simp only [Option.bind_eq_some_iff,guarded,Option.some.injEq] at ok ⊢
      · obtain ⟨i,eq,_,sg,_⟩ := ok; exact ⟨i,which eq,sg⟩
      · exact ok.choose_spec.1
      · obtain ⟨_,eq,_⟩ := ok
        obtain ⟨i,eq⟩ := Option.isSome_iff_exists.mp eq
        exact ⟨i,which eq⟩
    · cases op <;> simp only [Option.bind_eq_some_iff,guarded,Option.some.injEq] at ok
      · obtain ⟨_,_,_,_,rfl⟩ := ok; exact m
      · obtain ⟨_,_,rfl⟩ := ok; exact m
      · obtain ⟨_,_,rfl⟩ := ok; exact m
  case Binary op left right =>
    obtain ⟨a,u',first,b,w,second,ok⟩ := ok
    obtain ⟨x,r,read,one,m⟩ := operandOk m first
    obtain ⟨y,r',read',two,m⟩ := operandOk m second
    refine Safe.bind (needed read (P := (· = (x,r))) rfl) ?_
    rintro _ rfl
    refine Safe.bind (needed read' (P := (· = (y,r')))  rfl) ?_
    rintro _ rfl
    split at ok
    · rename_i eq
      simp only [Option.bind_eq_some_iff,guarded,Option.some.injEq] at ok
      obtain ⟨_,⟨rfl,copy,rfl⟩,rfl⟩ := ok
      exact Safe.bind (equalOk eq copy one two) fun z fine => ⟨fine,m⟩
    · rename_i eq
      simp only [Option.bind_eq_some_iff,guarded,Option.some.injEq] at ok
      obtain ⟨i,int,_,⟨rfl,rfl⟩,rfl⟩ := ok
      cases which int
      obtain ⟨n,rfl,left⟩ := isNumber one
      obtain ⟨k,rfl,right⟩ := isNumber two
      exact Safe.bind (binaryOk eq left right) fun z fine => ⟨fine,m⟩
  case Cast o to wrapping =>
    obtain ⟨t,u',first,_,⟨int,rfl⟩,rfl⟩ := ok
    obtain ⟨x,r,read,one,m⟩ := operandOk m first
    obtain ⟨i,int⟩ := Option.isSome_iff_exists.mp int
    cases which int
    obtain ⟨n,rfl,left⟩ := isNumber one
    refine Safe.bind (needed read (P := (· = (number n i,r))) rfl) ?_
    rintro _ rfl
    simp only [number]
    cases calc' : convert wrapping (Data.signed to) (Data.bits to) n with
    | ok z => exact ⟨.number (inType.mpr (convertFits calc')),m⟩
    | error e => obtain ⟨_,rfl,_⟩ := convertError.mp calc'; exact ⟨by simp,by simp,by simp⟩
  case Load q =>
    obtain ⟨t,types,_,⟨safe,copy,rfl⟩,rfl⟩ := ok
    obtain ⟨v,d,pi,x,_,_,_,found,_,good,_⟩ := complete' m types safe
    refine Safe.bind (needed (loaded found (hasLive good)) (P := (· = x)) rfl) ?_
    rintro _ rfl
    simp only [freeOwners copy good,List.isEmpty_nil,require,if_true]
    exact ⟨good,m⟩
  case Len q =>
    obtain ⟨t,types,e,n,shape,_,⟨safe,small,rfl⟩,rfl⟩ := ok
    obtain ⟨d,w,win⟩ := windowed m types shape (readyReaches safe) fun _ _ _ _ at' go => readyFull m safe at' go
    refine Safe.bind (needed win.found (P := (· = w)) rfl) ?_
    rintro w rfl
    refine ⟨.number ?_,m⟩
    have low : w.hi - w.lo < 2^64 := by
      cases n with
      | none => exact win.small rfl
      | some k => rw [win.size k rfl]; simpa using small
    simp only [Data.inRange,Data.signed,Data.bits,Bool.false_eq_true,if_false,decide_eq_true_eq]
    omega
  case Struct i os =>
    obtain ⟨ts,u',first,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i sd found
    simp only [Option.bind_eq_some_iff,guarded,Option.some.injEq] at ok
    obtain ⟨_,⟨rfl,rfl⟩,rfl⟩ := ok
    obtain ⟨vs,r,read,len,_,all,m⟩ := operandsOk m first
    refine Safe.bind (needed read (P := (· = (vs,r))) rfl) ?_
    rintro _ rfl
    refine ⟨.record found (by simpa using len) fun k x fd at' at'' => ?_,m⟩
    exact all k x fd.ty at' (by simp [at''])
  case Array os =>
    obtain ⟨ts,u',first,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i e n
    simp only [Option.bind_eq_some_iff,guarded,Option.some.injEq,List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,⟨rfl,same⟩,rfl⟩ := ok
    obtain ⟨vs,r,read,len,len',all,m⟩ := operandsOk m first
    refine Safe.bind (needed read (P := (· = (vs,r))) rfl) ?_
    rintro _ rfl
    refine ⟨?_,m⟩
    rw [← len',← len]
    refine .array fun x inside => ?_
    obtain ⟨k,at'⟩ := List.mem_iff_getElem?.mp inside
    have lt : k < ts.length := by rw [← len]; exact (List.getElem?_eq_some_iff.mp at').choose
    have at'' := List.getElem?_eq_getElem lt
    have good := all k x _ at' at''
    rwa [same _ (List.getElem_mem lt)] at good
  case Repeat o n =>
    obtain ⟨t,u',first,_,⟨rfl,few⟩,rfl⟩ := ok
    obtain ⟨x,r,read,good,m⟩ := operandOk m first
    refine Safe.bind (needed read (P := (· = (x,r))) rfl) ?_
    rintro _ rfl
    have fine : (x.owners.isEmpty || n == 1) = true := by
      rcases few with rfl | copy
      · simp
      · simp [freeOwners copy good]
    simp only [fine,require,if_true]
    refine ⟨?_,m⟩
    have := Has.array (p := p) (h := false) (t := t) (xs := List.replicate n x)
      fun y inside => by rw [List.eq_of_mem_replicate inside]; exact good
    simpa using this
  case Some o =>
    obtain ⟨t,u',first,_,rfl,rfl⟩ := ok
    obtain ⟨x,r,read,good,m⟩ := operandOk m first
    refine Safe.bind (needed read (P := (· = (x,r))) rfl) ?_
    rintro _ rfl
    exact ⟨.some good,m⟩
  case None =>
    split at ok <;> try contradiction
    cases ok
    exact ⟨.none,m⟩
  case Variant i k os =>
    obtain ⟨ts,u',first,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i sd found
    simp only [Option.bind_eq_some_iff,guarded,Option.some.injEq] at ok
    obtain ⟨_,⟨low,rfl,rfl⟩,rfl⟩ := ok
    obtain ⟨vs,r,read,len,_,all,m⟩ := operandsOk m first
    refine Safe.bind (needed read (P := (· = (vs,r))) rfl) ?_
    rintro _ rfl
    exact ⟨.variant found low len all,m⟩
  case Tag q =>
    obtain ⟨t,types,n,known,_,⟨safe,small,rfl⟩,rfl⟩ := ok
    obtain ⟨v,d,pi,x,_,_,_,found,_,good,_⟩ := complete' m types safe
    obtain ⟨j,tag,lt⟩ := taggedBy known (widen good) (fullKind good)
    refine Safe.bind (needed found (P := (· = (v,pi,x))) rfl) ?_
    rintro _ rfl
    refine Safe.bind (needed tag (P := (· = j)) rfl) ?_
    rintro _ rfl
    refine ⟨.number ?_,m⟩
    simp only [Data.inRange,Data.signed,Data.bits,Bool.false_eq_true,if_false,decide_eq_true_eq]
    omega
  case Unbox o =>
    split at ok <;> try contradiction
    simp only [Option.bind_eq_some_iff,guarded,Option.some.injEq,Prod.exists] at ok
    obtain ⟨t,u',first,_,rfl,rfl⟩ := ok
    obtain ⟨x,r,read,good,m⟩ := operandOk m first
    obtain ⟨id,y,rfl,_⟩ := ofBox rfl (widen good) (fullKind good)
    refine Safe.bind (needed read (P := (· = (_,r))) rfl) ?_
    rintro _ rfl
    cases good with
    | box inner => exact ⟨inner,retire m⟩
  case Unpack o =>
    split at ok <;> try contradiction
    simp only [Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨t,u',first,ok⟩ := ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i sd found
    simp only [Option.bind_eq_some_iff,guarded,Option.some.injEq] at ok
    obtain ⟨_,⟨_,shape⟩,rfl⟩ := ok
    obtain ⟨x,r,read,good,m⟩ := operandOk m first
    cases good with
    | gap ok => contradiction
    | record seen len all =>
      rename_i xs
      rw [found] at seen; cases seen
      obtain ⟨y,rfl,inner⟩ := oneTyped shape (by simpa using len) fun k x t at' at'' => by
        rw [List.getElem?_map,Option.map_eq_some_iff] at at''
        obtain ⟨fd,at'',rfl⟩ := at''
        exact all k x fd at' at''
      refine Safe.bind (needed read (P := (· = (_,r))) rfl) ?_
      rintro _ rfl
      exact ⟨inner,m⟩

#print axioms operandOk
#print axioms operandsOk
#print axioms rvalueOk

end Makoto.S1.Raw.Full.Static
