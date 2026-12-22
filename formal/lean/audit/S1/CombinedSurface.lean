import CombinedGeneral

/-! Derive a theorem indexed directly by the raw function table. A
    caller supplies ordinary argument words and the translated clauses
    of that declaration. It need not supply a routine, a statement
    decoding, a table row or a precondition of the S1 translation. -/
namespace Makoto.S1.Linear.Combined
open Bridge
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def words (raw : Schema.Func) := scalarSlots raw (List.range raw.params.length)

def returnsWord (raw : Schema.Func) :=
  Mutable.returnWord (if isBox raw.ret then .Int .U32 else raw.ret)

def requests (raw : Schema.Func) :=
  raw.requires.mapM (Mutable.clause (words raw) .here)

def promises (raw : Schema.Func) (word : Bool) :=
  raw.ensures.mapM (Mutable.clause (words raw) (.post (word && !isBox raw.ret)))

def Interface (raw : Schema.Func) (r : Routine) :=
  r.start = ownerArgs raw ∧ r.fn.params = raw.params.map Schema.Param.mode ∧
  r.fn.base.name = fullName raw ∧ r.fn.base.arity = raw.params.length ∧
  returnsWord raw = some r.fn.returnsWord ∧ requests raw = some r.fn.base.requires ∧
  promises raw r.fn.returnsWord = some r.fn.base.ensures ∧
  ∃ rank, raw.decreases.mapM (Mutable.formula (words raw) 128 .here .math) = some rank ∧
    r.fn.base.rank = if rank.isEmpty then none else some rank

def Domain (raw : Schema.Func) (xs : List Int) :=
  xs.length = raw.params.length ∧ (∀ x ∈ xs, wf x) ∧
    ∃ req, requests raw = some req ∧ clauses (initial xs) none req

def Reply (raw : Schema.Func) (xs : List Int) (out : State) (v : Int) :=
  wf v ∧
  (∀ i arg, raw.params[i]? = some arg → (out i).isSome = true ∧
    (arg.mode ≠ .RefMut → out i = xs[i]?)) ∧
  ∃ word ens, returnsWord raw = some word ∧ promises raw word = some ens ∧
    clauses (Mutable.pair (initial xs) out) (if word then some v else none) ens

variable {p : Schema.Program} {ds : Linear.Table} {raw : Schema.Func}
    {i : Nat} {r : Routine} {xs : List Int} {t : State} {v : Int}

theorem interface (read : procedure p i raw = some r) : Interface raw r := by
  simp only [procedure,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at read
  obtain ⟨_,_,_,_,_,_,word,ret,req,requires,ens,ensures,rank,decreases,
    ⟨_,_⟩,_,_,_,rfl⟩ := read
  exact ⟨rfl,rfl,rfl,rfl,ret,requires,ensures,rank,decreases,rfl⟩

theorem Interface.domain (shape : Interface raw r) :
    pre r.fn.base (initial xs) ↔ Domain raw xs := by
  obtain ⟨_,_,_,arity,_,req,_⟩ := shape
  constructor
  · rintro ⟨ys,eq,len,bounds,good⟩
    have same : xs = ys := List.ext_getElem? (fun i => congrFun eq i)
    subst ys
    exact ⟨len.trans arity,bounds,_,req,good⟩
  · rintro ⟨len,bounds,qs,parsed,good⟩
    cases Option.some.inj (parsed.symm.trans req)
    exact ⟨xs,rfl,len.trans arity.symm,bounds,good⟩

theorem Interface.reply (shape : Interface raw r) (ok : Mutable.post r.fn (initial xs) t v) :
    Reply raw xs t v := by
  obtain ⟨_,params,_,_,typed,_,ens,_⟩ := shape
  refine ⟨ok.2.1,?_,r.fn.returnsWord,r.fn.base.ensures,typed,ens,ok.2.2⟩
  intro i arg hit
  have lt : i < r.fn.params.length := by
    rw [params,List.length_map]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  exact ⟨ok.1.live i lt,fun frozen => ok.1.frozen i lt (by simp [params,hit,frozen])⟩

theorem row (rows : Rows p ds) (user : 5 ≤ i) (found : p.fns[i]? = some raw) :
    ∃ r, ds[i]? = some (.routine r) ∧ procedure p i raw = some r ∧ Interface raw r := by
  obtain ⟨e,pos,ok⟩ := rows.2 i raw found
  rw [decodeAt,if_neg (by omega)] at ok
  obtain ⟨r,read,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact ⟨r,pos,read,interface read⟩

#print axioms interface
#print axioms Interface.domain
#print axioms Interface.reply
#print axioms row
end Makoto.S1.Linear.Combined
