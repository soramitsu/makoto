import audit.NativeProof.PointwiseIdSource
import audit.NativeProof.DescentSymbols
import audit.NativeProof.PointwiseStore

/-! The successful calls below read the key table *after* append-only
interning. Cache misses, unsupported terms and resource refusals need no
semantic result. The probe ranges over all integers.

`np_pointwise.mkt` names a value by the address that `ob_term::mk` returns.
Equal keys share one address and a new key takes a free address, so each
address stands for one entry of the table here. The pass adds an entry at
the first use of its address and counts the entries against its limit.
The probe is a new binder, which occurs in no source term. -/
namespace NativeProof.PointwiseIds
open PointwiseIdSource Descent.Symbols

inductive Tag where | atom (a : Nat) | op (o : Nat) | app | probe deriving DecidableEq
abbrev Key := TermKey Tag
abbrev Table (V : Type) := State Tag V

structure World (V : Type) where
  atom : Nat → V
  op : Nat → V → V → V
  app : V → List V → V
  probe : V
  default : V

def meaning (m : World V) : Tag → List V → V
  | .atom x, [] => m.atom x
  | .op o, [x,y] => m.op o x y
  | .app, h::xs => m.app h xs
  | .probe, [] => m.probe
  | _, _ => m.default

/-- The count equals the number of distinct occupied map keys: every miss
appends one entry, including the first; a hit leaves the table unchanged. -/
def step (s : Table V) (k : Key) (v : V) : Option (Table V × Nat) := do
  if s.values.length >= 4096 then none else
    let (next,id) := intern s k v
    return (next, if freshAtEnd || (s.lookup k).isSome then id else 0)

theorem step_sound (m : World V) (s : Table V) (h : Sound (meaning m) s)
    (k : Key) (vs : List V) (args : operands s.values k.children = some vs)
    (got : step s k (meaning m k.tag vs) = some (t,i)) :
    Sound (meaning m) t ∧ t.values[i]? = some (meaning m k.tag vs) ∧
      (∀ old j, s.lookup old = some j → t.lookup old = some j) ∧
      t.lookup k = some i := by
  by_cases bound : s.values.length < 4096
  · have below : ¬ s.values.length >= 4096 := by omega
    simp [step,below,freshAtEnd] at got
    rcases got with ⟨rfl, rfl⟩
    obtain ⟨sound, atId⟩ := intern_sound _ _ h _ _ args
    refine ⟨sound, atId, ?_, ?_⟩
    · intro old j present
      cases hit : s.lookup k with
      | some found => simpa [intern, hit] using present
      | none =>
        have ne : old ≠ k := by intro eq; subst old; simp_all
        simpa [intern,hit,State.insert,State.fresh,ne] using present
    · cases hit : s.lookup k <;> simp [intern,hit,State.insert,State.fresh]
  · have over : s.values.length >= 4096 := by omega
    simp [step,over] at got

def put (old : Nat → α) (x : Nat) (a : α) : Nat → α := fun j => if j = x then a else old j
abbrev IDs := Nat → Option Nat
def bind (ids : IDs) (x i : Nat) : IDs :=
  if nearest then put ids x (some i) else fun j => (ids j).orElse fun _ => if j=x then some i else none
def Fits (tab : Table V) (ids : IDs) (ρ : Nat → V) :=
  ∀ x i, ids x = some i → tab.values[i]? = some (ρ x)

theorem binding (s : Table V) (ids : IDs) (ρ : Nat → V) (ok : Fits s ids ρ)
    (v : V) (has : s.values[i]? = some v) : Fits s (bind ids x i) (put ρ x v) := by
  intro j q look
  by_cases same : j=x
  · subst j; simp [bind,nearest,put] at look ⊢; subst q; exact has
  · simp [bind,nearest,put,same] at look ⊢; exact ok j q look

theorem alias (s : Table V) (ids : IDs) (ρ : Nat → V) (ok : Fits s ids ρ)
    (rhs : V) (trueEquality : ρ x = rhs) (computed : s.values[i]? = some rhs) :
    Fits s (put ids x (some (if aliasRhs then i else 0))) ρ := by
  intro j q h
  by_cases same : j=x
  · subst j; simp [put,aliasRhs] at h; subst q; simpa [trueEquality] using computed
  · exact ok j q (by simpa [put,same] using h)

mutual
  inductive E where
    | var (x : Nat) | atom (a : Nat) | probe
    | op (o : Nat) (l r : E) | app (h : E) (params : Args) | letE (x : Nat) (rhs body : E)
  inductive Args where | nil | cons (e : E) (tail : Args)
end
mutual
  def eval (m : World V) (ρ : Nat → V) : E → V
    | .var x => ρ x | .atom a => m.atom a | .probe => m.probe
    | .op o l r => m.op o (eval m ρ l) (eval m ρ r)
    | .app h args => m.app (eval m ρ h) (evalArgs m ρ args)
    | .letE x rhs body => eval m (put ρ x (eval m ρ rhs)) body
  def evalArgs (m : World V) (ρ : Nat → V) : Args → List V
    | .nil => [] | .cons h t => eval m ρ h :: evalArgs m ρ t
end
mutual
  def read (lookup : Key → Option Nat) (ids : IDs) : E → Option Nat
    | .var x => ids x | .atom a => lookup ⟨.atom a,[]⟩ | .probe => lookup ⟨.probe,[]⟩
    | .op o a b => do
      let i ← read lookup ids a
      let j ← read lookup ids b
      lookup ⟨.op o, if binaryOrder then [i,j] else [j,i]⟩
    | .app h as => do
      let xs ← readArgs lookup ids as
      let f ← read lookup ids h
      lookup ⟨.app, f::(if argOrder then xs else xs.reverse)⟩
    | .letE x a b => do read lookup (bind ids x (← read lookup ids a)) b
  def readArgs (lookup : Key → Option Nat) (ids : IDs) : Args → Option (List Nat)
    | .nil => some [] | .cons h t => do return (← read lookup ids h)::(← readArgs lookup ids t)
end

private theorem fetched (m : World V) (s : Table V) (ok : Sound (meaning m) s)
    (k : Key) (vs : List V) (got : s.lookup k = some i) (ins : operands s.values k.children = some vs) :
    s.values[i]? = some (meaning m k.tag vs) := by
  obtain ⟨ws,a,v⟩ := ok k i got
  rw [ins] at a
  cases a; exact v

mutual
  theorem read_sound (m : World V) (s : Table V) (ok : Sound (meaning m) s)
      (ids : IDs) (ρ : Nat → V) (fit : Fits s ids ρ) (e : E) (i : Nat)
      (got : read s.lookup ids e = some i) : s.values[i]? = some (eval m ρ e) := by
    cases e with
    | var x => exact fit x i got
    | atom a => exact fetched m s ok ⟨.atom a,[]⟩ [] got rfl
    | probe => exact fetched m s ok ⟨.probe,[]⟩ [] got rfl
    | op o a b =>
      cases ha : read s.lookup ids a with
      | none => simp [read,ha] at got
      | some l =>
        cases hb : read s.lookup ids b with
        | none => simp [read,ha,hb] at got
        | some r =>
          simp [read,ha,hb,binaryOrder] at got
          exact fetched m s ok ⟨.op o,[l,r]⟩ [eval m ρ a,eval m ρ b] got
            (by simp [operands,List.mapM_cons,read_sound m s ok ids ρ fit a l ha,
                         read_sound m s ok ids ρ fit b r hb])
    | app f args =>
      cases hs : readArgs s.lookup ids args with
      | none => simp [read,hs] at got
      | some xs =>
        cases hf : read s.lookup ids f with
        | none => simp [read,hs,hf] at got
        | some id =>
          have hxs := args_sound m s ok ids ρ fit args xs hs
          simp [operands] at hxs
          simp [read,hs,hf,argOrder] at got
          exact fetched m s ok ⟨.app,id::xs⟩ (eval m ρ f::evalArgs m ρ args) got
            (by simp [operands,List.mapM_cons,read_sound m s ok ids ρ fit f id hf,hxs])
    | letE x a b =>
      cases ha : read s.lookup ids a with
      | none => simp [read,ha] at got
      | some id =>
        simp [read,ha] at got
        exact read_sound _ _ ok _ _ (binding s ids ρ fit _ (read_sound m s ok ids ρ fit a id ha)) b i got
  theorem args_sound (m : World V) (s : Table V) (ok : Sound (meaning m) s)
      (ids : IDs) (ρ : Nat → V) (fit : Fits s ids ρ) (es : Args) (is : List Nat)
      (got : readArgs s.lookup ids es = some is) : operands s.values is = some (evalArgs m ρ es) := by
    cases es with
    | nil => simp [readArgs] at got; subst is; rfl
    | cons a as =>
      cases ha : read s.lookup ids a with
      | none => simp [readArgs,ha] at got
      | some k =>
        cases ht : readArgs s.lookup ids as with
        | none => simp [readArgs,ha,ht] at got
        | some ks =>
          simp [readArgs,ha,ht] at got; subst is
          have tail := args_sound m s ok ids ρ fit as ks ht
          unfold operands at tail
          simp [operands, List.mapM_cons, evalArgs, read_sound m s ok ids ρ fit a k ha, tail]
end

/-- No successful allocation invalidates previously returned IDs, including
IDs stored in outer variables, lexical scopes, bounds or update records. -/
theorem keep_values (s : Table V) (k : Key) (v : V) {j : Nat} {a : V}
    (got : step s k v = some (t,i)) (old : s.values[j]? = some a) :
    t.values[j]? = some a := by
  by_cases over : s.values.length >= 4096
  · simp [step,over] at got
  · simp [step,over,freshAtEnd] at got
    rcases got with ⟨rfl,rfl⟩
    cases hit : s.lookup k with
    | some n => simpa [intern,hit] using old
    | none => simpa [intern,hit,State.insert,State.fresh] using value_extend old [v]

theorem empty_table (m : World V) :
    Sound (meaning m) (⟨[], fun _ => none⟩ : Table V) := by intro k i hit; cases hit

/-- A source equality learned from a true conjunct can freely refer to the
old SSA binding. Alias replacement requires the two denotations to agree. -/
theorem learn_eq (m : World V) (s : Table V) (ok : Sound (meaning m) s) (ρ : Nat → V)
    (ids : IDs) (fit : Fits s ids ρ) (rhs : E) (got : read s.lookup ids rhs = some i)
    (fact : ρ x = eval m ρ rhs) : Fits s (put ids x (some (if aliasRhs then i else 0))) ρ :=
  alias s ids ρ fit _ fact (read_sound m s ok ids ρ fit rhs i got)

def formalIDs (ids : IDs) : List Nat → List Nat → IDs
  | x::xs,i::is => formalIDs (bind ids x i) xs is
  | _,_ => ids

def formalValues (ρ : Nat → V) : List Nat → List V → Nat → V
  | x::xs,v::vs => formalValues (put ρ x v) xs vs
  | _,_ => ρ

theorem formal_frame (s : Table V) (ids : IDs) (ρ : Nat → V) (fit : Fits s ids ρ)
    (names ks : List Nat) (vs : List V) (hs : operands s.values ks = some vs) :
    Fits s (formalIDs ids names (if formalOrder then ks else ks.reverse)) (formalValues ρ names vs) := by
  simp only [formalOrder,↓reduceIte]
  induction names generalizing ids ρ ks vs with
  | nil => exact fit
  | cons x xs ih =>
    cases ks with
    | nil => simp [operands] at hs; subst vs; exact fit
    | cons k ks =>
      cases hk : s.values[k]? with
      | none => simp [operands,List.mapM_cons,hk] at hs
      | some v =>
        cases ts : operands s.values ks with
        | none => unfold operands at ts; simp [operands,List.mapM_cons,hk,ts] at hs
        | some vals =>
          have rest := ts
          unfold operands at ts
          simp [operands,List.mapM_cons,hk,ts] at hs
          subst vs
          exact ih _ _ (binding s ids ρ fit v hk) ks vals rest

/-- Exact remaining specification premise. The instantiated typed declaration
with its fresh formal arguments must denote this application; its preconditions,
defaults and all nested expansion equations belong to that premise. -/
theorem expanded (m : World V) (s : Table V) (ok : Sound (meaning m) s)
    (ids : IDs) (ρ : Nat → V) (fit : Fits s ids ρ)
    (head body : E) (names : List Nat) (args : Args) (ks : List Nat)
    (argsRead : readArgs s.lookup ids args = some ks)
    (got : read s.lookup (formalIDs ids names (if formalOrder then ks else ks.reverse)) body = some i)
    (equation : eval m (formalValues ρ names (evalArgs m ρ args)) body =
      m.app (eval m ρ head) (evalArgs m ρ args)) :
    s.values[i]? = some (eval m ρ (.app head args)) := by
  apply Eq.trans (read_sound m s ok _ _ (formal_frame s ids ρ fit names ks _ (args_sound m s ok ids ρ fit _ _ argsRead)) body i got)
  exact congrArg some equation

/-- The numeric lookup and resulting IDs are independent of the probe value.
Different typed valuations may interpret the table differently. -/
theorem all_probes (lookup : Key → Option Nat) (left right : E) (a b : IDs)
    (leftRead : read lookup a left = some i) (rightRead : read lookup b right = some i)
    (world : Int → World V) (tables : Int → Table V) (ρ σ : Int → Nat → V)
    (sameKeys : ∀ k, (tables k).lookup = lookup)
    (sound : ∀ k, Sound (meaning (world k)) (tables k))
    (fitA : ∀ k, Fits (tables k) a (ρ k)) (fitB : ∀ k, Fits (tables k) b (σ k)) :
    ∀ k, eval (world k) (ρ k) left = eval (world k) (σ k) right := by
  intro k
  obtain l := read_sound (world k) (tables k) (sound k) a (ρ k) (fitA k) left i (by simpa [sameKeys] using leftRead)
  obtain r := read_sound (world k) (tables k) (sound k) b (σ k) (fitB k) right i (by simpa [sameKeys] using rightRead)
  exact Option.some.inj (l.symm.trans r)

/-- An expression compiled under a probe binding can represent an arbitrary
integer. The store matcher's common-expression comparison suffices pointwise. -/
theorem prefix_expression (m : Int → World Int) (tab : Int → Table Int) (lookup : Key → Option Nat)
    (ρ : Int → Nat → Int) (ids : IDs) (x y probeId i : Nat) (left right : E)
    (same : ∀ k, (tab k).lookup = lookup) (ok : ∀ k, Sound (meaning (m k)) (tab k))
    (base : ∀ k, Fits (tab k) ids (ρ k)) (probe : lookup ⟨.probe,[]⟩ = some probeId)
    (arbitrary : ∀ k, (m k).probe = k)
    (lhs : read lookup (bind ids x probeId) left = some i)
    (rhs : read lookup (bind ids y probeId) right = some i) :
    ∀ k, eval (m k) (put (ρ k) x k) left = eval (m k) (put (ρ k) y k) right := by
  have per k : (tab k).values[probeId]? = some k := by
    have h := fetched (m k) (tab k) (ok k) ⟨.probe,[]⟩ [] (by simpa [same] using probe) rfl
    simpa [meaning, arbitrary] using h
  exact all_probes lookup left right _ _ lhs rhs m tab _ _ same ok
    (fun k => binding _ _ _ (base k) _ (per k)) (fun k => binding _ _ _ (base k) _ (per k))

/-- Numeric part of the real map. With full constructor equality, only an
unoccupied key changes its cardinality, and it gets the prior cardinality. -/
structure Raw where
  count : Nat
  lookup : Key → Option Nat

def allocate (r : Raw) (key : Key) : Raw :=
  match r.lookup key with
  | some _ => r
  | none => ⟨r.count+1, fun j => if j=key then some (if freshAtEnd then r.count else 0) else r.lookup j⟩

inductive Reached : Raw → Prop
  | empty : Reached ⟨0,fun _ => none⟩
  | add {r} (prior : Reached r) (key : Key) (space : r.count < 4096)
      (backward : ∀ j ∈ key.children, j < r.count) : Reached (allocate r key)

private theorem values_exist (vs : List V) (ids : List Nat)
    (bound : ∀ j ∈ ids, j < vs.length) : ∃ xs, operands vs ids = some xs := by
  induction ids with
  | nil => exact ⟨[],rfl⟩
  | cons k ks ih =>
    have h := bound k (by simp)
    obtain ⟨xs,rest⟩ := ih (fun j hj => bound j (by simp [hj]))
    unfold operands at rest
    exact ⟨vs[k] :: xs, by simp [operands,List.mapM_cons,List.getElem?_eq_getElem h,rest]⟩

/-- Every successful numeric allocation trace admits a meaning at *every*
probe valuation. Neither the numeric table nor allocated IDs consult values. -/
theorem realize (m : World V) (r : Raw) (run : Reached r) :
    ∃ s : Table V, s.lookup = r.lookup ∧ s.values.length = r.count ∧ Sound (meaning m) s := by
  induction run with
  | empty => exact ⟨⟨[],fun _ => none⟩,rfl,rfl,empty_table m⟩
  | @add r prev key space backward ih =>
    obtain ⟨s,keys,len,sound⟩ := ih
    obtain ⟨vs,ins⟩ := values_exist s.values key.children (fun j hj => by rw [len]; exact backward j hj)
    let v := meaning m key.tag vs
    cases hit : r.lookup key with
    | some i => exact ⟨s, by simpa [allocate,hit] using keys, by simpa [allocate,hit] using len, sound⟩
    | none =>
      have miss : s.lookup key = none := by rw [keys]; exact hit
      have ret := (intern_sound _ _ sound key vs ins).1
      refine ⟨s.insert key v, ?_, ?_, ?_⟩
      · funext j; simp [State.insert,State.fresh,allocate,hit,keys,len,freshAtEnd]
      · simp [State.insert,State.fresh,allocate,hit,len]
      · simpa [intern,miss,v] using ret

/-- Rows of the source scope trace: an outer binder starts from its own
variable atom; an unconditional equality may subsequently replace its key.
Facts about unrelated or unsupported terms leave the map alone. -/
inductive Aliases (m : World V) (ρ : Nat → V) (r : Raw) : IDs → Prop
  | empty : Aliases m ρ r (fun _ => none)
  | outer {ids} (prior : Aliases m ρ r ids) (x tag i : Nat)
      (represents : m.atom tag = ρ x) (found : r.lookup ⟨.atom tag,[]⟩ = some i) :
      Aliases m ρ r (put ids x (some i))
  | learn {ids} (prior : Aliases m ρ r ids) (x : Nat) (rhs : E) (i : Nat)
      (computed : read r.lookup ids rhs = some i) (premise : ρ x = eval m ρ rhs) :
      Aliases m ρ r (put ids x (some (if aliasRhs then i else 0)))

theorem aliases_sound (m : World V) (ρ : Nat → V) (r : Raw) (s : Table V)
    (same : s.lookup = r.lookup) (ok : Sound (meaning m) s) (env : Aliases m ρ r ids) : Fits s ids ρ := by
  induction env with
  | empty => intro x i h; cases h
  | outer prior x tag i represents found ih =>
    intro j q hj
    by_cases eq : j=x
    · subst j; simp [put] at hj; subst q
      have got := fetched m s ok ⟨.atom tag,[]⟩ [] (by simpa [same] using found) rfl
      simpa [meaning,represents] using got
    · exact ih j q (by simpa [put,eq] using hj)
  | learn prior x rhs i computed premise ih =>
    exact learn_eq m s ok ρ _ ih rhs (by simpa [same] using computed) premise

/-- For the allocator reached from empty, the two reads made by the prefix
matcher yield equal expressions at every probe. No denotation table is assumed. -/
theorem reached_prefix (r : Raw) (run : Reached r) (m : Int → World Int)
    (ρ : Int → Nat → Int) (ids : IDs) (scope : ∀ k, Aliases (m k) (ρ k) r ids)
    (x y probeId id : Nat) (before after : E)
    (probe : r.lookup ⟨.probe,[]⟩ = some probeId) (arbitrary : ∀ k, (m k).probe = k)
    (a : read r.lookup (bind ids x probeId) before = some id)
    (b : read r.lookup (bind ids y probeId) after = some id) :
    ∀ k, eval (m k) (put (ρ k) x k) before = eval (m k) (put (ρ k) y k) after := by
  intro k
  obtain ⟨s,keys,_,ok⟩ := realize (m k) r run
  have base := aliases_sound (m k) (ρ k) r s keys ok (scope k)
  have v := fetched (m k) s ok ⟨.probe,[]⟩ [] (by simpa [keys] using probe) rfl
  have v' : s.values[probeId]? = some k := by simpa [meaning,arbitrary] using v
  have l := read_sound _ s ok _ _ (binding s ids _ base _ v') before id (by simpa [keys] using a)
  have h := read_sound _ s ok _ _ (binding s ids _ base _ v') after id (by simpa [keys] using b)
  exact Option.some.inj (l.symm.trans h)

/-- Compose the common-ID theorem with the prelude list-store theorem. The
single hit equality can in turn use `expanded` for an authenticated spec call. -/
theorem store (r : Raw) (run : Reached r) (m : Int → World Int) (ρ : Int → Nat → Int)
    (ids : IDs) (scope : ∀ k, Aliases (m k) (ρ k) r ids) (x y probeId id : Nat) (left right : E)
    (probe : r.lookup ⟨.probe,[]⟩ = some probeId) (arbitrary : ∀ k, (m k).probe = k)
    (a : read r.lookup (bind ids x probeId) left = some id)
    (b : read r.lookup (bind ids y probeId) right = some id)
    (original : List Int) (index word : Int) (bound : index < Makoto.Seq.len original)
    (hit : eval (m index) (put (ρ index) y index) right = word)
    (prior : PointwiseStore.prefixHolds original index (fun k => eval (m k) (put (ρ k) x k) left)) :
    PointwiseStore.prefixHolds (Makoto.Seq.update original index word) (index+1)
      (fun k => eval (m k) (put (ρ k) y k) right) := by
  apply PointwiseStore.extends_prefix original original _ index index _ word _ _ _ prior
  exact ⟨rfl,rfl,bound,rfl,rfl,reached_prefix r run m ρ ids scope x y probeId id left right probe arbitrary a b,hit⟩

end NativeProof.PointwiseIds
