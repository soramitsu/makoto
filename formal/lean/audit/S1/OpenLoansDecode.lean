import OpenLoansSource

/-! Give the unit entry the same statement decoder as every
procedure. Retain all function positions, including the five leading
builtins. A call cannot use the entry as a callee. -/
namespace Makoto.S1.Mutable.OpenLoans
open Bridge Emit Owned
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000



def lower (p : Schema.Program) : Nat → List Schema.Func → Option Table
  | _,[] => some []
  | i,f::fs => return (← decodeAt p i f) :: (← lower p (i+1) fs)

def unit (raw : Schema.Func) (f : Fn) :=
  raw.name.modName == "main" && raw.name.name == "main" && raw.params.isEmpty &&
  raw.requires.isEmpty && raw.ensures.isEmpty && raw.decreases.isEmpty &&
  (match raw.ret with | .Unit => true | _ => false) &&
  f.base.arity == 0 && f.base.requires.isEmpty && !f.returnsWord

def links (ds : Table) (main : Nat) (f : Fn) : Step → Bool
  | .call _ dst j args => j != main && match ds[j]? with
    | some (.proc g) => dst.isSome == g.returnsWord && legal f.mutable g.params args dst
    | _ => false
  | _ => true

def closedCalls (ds : Table) (main : Nat) :=
  ds.all fun
    | .proc f => f.steps.all (links ds main f)
    | .builtin => true
    | .main => false

def decode (p : Schema.Program) : Option Table := do
  guard (header p)
  let i ← p.entry
  let raw ← p.fns[i]?
  let ds ← lower p 0 p.fns
  let .proc f ← ds[i]? | none
  guard (unit raw f && closed ds && closedCalls ds i)
  return ds

variable {p : Schema.Program} {ds : Table} {i j : Nat} {f : Fn} {c : Site}

def Rows (p : Schema.Program) (ds : Table) :=
  ds.length = p.fns.length ∧
  ∀ i raw, p.fns[i]? = some raw → ∃ e, ds[i]? = some e ∧ decodeAt p i raw = some e

theorem positions {fs : List Schema.Func} (ok : lower p i fs = some ds) :
    ds.length = fs.length ∧
    ∀ j raw, fs[j]? = some raw → ∃ e, ds[j]? = some e ∧ decodeAt p (i+j) raw = some e := by
  induction fs generalizing i ds with
  | nil => cases ok; exact ⟨rfl,by simp⟩
  | cons a fs ih =>
    rw [lower] at ok
    obtain ⟨e,head,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨next,tail,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    obtain ⟨count,all⟩ := ih tail
    refine ⟨by simp [count],?_⟩
    intro j raw hit
    cases j with
    | zero => cases hit; exact ⟨e,rfl,head⟩
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact all j raw hit

theorem inspected (ok : decode p = some ds) :
    header p = true ∧ Rows p ds ∧ closed ds = true ∧
    ∃ i raw g, p.entry = some i ∧ p.fns[i]? = some raw ∧ ds[i]? = some (.proc g) ∧
      unit raw g = true ∧ pre g.base (initial []) ∧ closedCalls ds i = true := by
  rw [decode] at ok
  obtain ⟨_,hdr,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨id,atId,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨raw,atFn,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,body,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨e,atE,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases e with
  | builtin | main => contradiction
  | proc g =>
    obtain ⟨_,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨len,all⟩ := positions body
    have rows : Rows p ds := ⟨len,by simpa only [Nat.zero_add] using all⟩
    have test : unit raw g = true ∧ closed ds = true ∧ closedCalls ds id = true := by
      simpa [guard,Bool.and_eq_true,and_assoc] using h
    refine ⟨by simpa [guard] using hdr,rows,test.2.1,id,raw,g,atId,atFn,atE,test.1,?_,test.2.2⟩
    have yes := test.1
    simp only [unit,Bool.and_eq_true] at yes
    have arity : g.base.arity = 0 := eq_of_beq yes.1.1.2
    have empty := List.isEmpty_iff.mp yes.1.2
    exact ⟨[],rfl,arity.symm,by simp,by simp [clauses,empty]⟩

theorem linked (ok : decode p = some ds) (atFn : ds[i]? = some (.proc f))
    (hit : c.step ∈ f.steps) :
    p.entry ≠ some c.callee ∧ ∃ g, ds[c.callee]? = some (.proc g) ∧
      c.dst.isSome = g.returnsWord ∧ legal f.mutable g.params c.args c.dst = true := by
  obtain ⟨_,_,_,main,_,_,start,_,_,_,_,checked⟩ := inspected ok
  have all : f.steps.all (links ds main f) = true :=
    List.all_eq_true.mp checked _ (List.mem_of_getElem? atFn)
  have test := List.all_eq_true.mp all _ hit
  rw [Site.step,links,Bool.and_eq_true] at test
  refine ⟨by rw [start]; exact fun eq => (bne_iff_ne.mp test.1) (Option.some.inj eq).symm,?_⟩
  obtain ⟨_,result⟩ := test
  split at result
  · rename_i g source
    exact ⟨_,source,by simpa [Bool.and_eq_true] using result⟩
  · contradiction

def Source (p : Schema.Program) (ds : Table) :=
  ∀ i f, ds[i]? = some (.proc f) → ∃ raw, p.fns[i]? = some raw ∧
    translate {p with entry := none} i raw = some (.proc f) ∧
    f.params = raw.params.map Schema.Param.mode ∧
    ∀ c : Site, c.step ∈ f.steps → Original raw c

theorem source (rows : Rows p ds) : Source p ds := by
  intro id fn found
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
  rw [rows.1] at lt
  have raw := List.getElem?_eq_getElem lt
  obtain ⟨entry,atId,parsed⟩ := rows.2 id _ raw
  cases Option.some.inj (atId.symm.trans found)
  obtain ⟨yes,params,all⟩ := aligned_row parsed
  exact ⟨_,raw,yes,params,fun c hit => original_call (all c hit)⟩

#print axioms source
#print axioms positions
#print axioms inspected
#print axioms linked
end Makoto.S1.Mutable.OpenLoans
