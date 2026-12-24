import CombinedDecode

/-! Pair each argument routed as an owner with its exact callee position.
    Check every call, including both arms of branches and loops. -/
namespace Makoto.S1.Linear.Combined
open Bridge Mutable
open Mutable.OpenLoans (closedCalls unit)
open Agreement (passive mask landing)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def disjoint (bs : Live) (args : List Owned.Actual) :=
  (Owned.edits args).all fun e => !(bs.contains e.2)

def wired (ds : Linear.Table) (bs : Live) (j : Nat) (args : List Owned.Actual) :=
  match ds[j]? with
  | some (.routine g) => g.start == (route bs args).map Prod.fst
  | _ => false

def callEffect (ds : Linear.Table) (bs : Live) (d : Option Nat) (j : Nat)
    (args : List Owned.Actual) : Action → Bool
  | .send is dst => disjoint bs args && landing bs d (.send is dst) &&
      wired ds bs j args && is == (route bs args).map Prod.snd
  | _ => false

def effect (ds : Linear.Table) (bs : Live) : Step → Action → Bool
  | .call _ d j args, u => callEffect ds bs d j args u
  | st,u => Agreement.effect bs st u

def validate (ds : Linear.Table) (bs : Live) (c : Mutable.Cmd) (a : Plan) : Bool :=
  match c,a with
  | .skip,.atom u => passive u
  | .atom step,.atom u => effect ds bs step u
  | .ret _ none,.finish => true
  | .ret _ (some _),.seq (.atom u) .finish => passive u
  | .brk _ d,.brk j | .cont _ d,.cont j => d == j
  | .seq c d,.seq a b | .branch _ _ c d,.either a b => validate ds bs c a && validate ds bs d b
  | .loop _ h _ _ _ d,.loop (.seq a (.either b (.brk 0))) => validate ds bs h a && validate ds bs d b
  | _,_ => false
termination_by structural c

def item (ds : Linear.Table) : Item → Bool
  | .routine r => validate ds (mask r) r.fn.body r.plan
  | _ => true


def interpret (p : Schema.Program) : Option Linear.Table := do
  guard (header p)
  let i ← p.entry
  let raw ← p.fns[i]?
  let ds ← lower p 0 p.fns
  let .routine r ← ds[i]? | none
  let t := ds.map erase
  guard (unit raw r.fn && closed t && closedCalls t i && ds.all balanced &&
    ds.all OpenBoxes.eligible && ds.all (item ds))
  return ds

variable {p : Schema.Program} {ds : Linear.Table} {i j : Nat} {f : Fn} {c : OpenLoans.Site}

def Rows (p : Schema.Program) (ds : Linear.Table) :=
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


structure Accepted (p : Schema.Program) (ds : Linear.Table) : Prop where
  good : header p = true
  rows : Rows p ds
  closed : Mutable.closed (ds.map erase) = true
  owners : ds.all balanced = true
  paired : ds.all OpenBoxes.eligible = true
  mixed : ds.all (item ds) = true
  main : ∃ i raw r, p.entry = some i ∧ p.fns[i]? = some raw ∧ ds[i]? = some (.routine r) ∧
    unit raw r.fn = true ∧ pre r.fn.base (initial []) ∧ closedCalls (ds.map erase) i = true

theorem inspected (ok : interpret p = some ds) : Accepted p ds := by
  rw [interpret] at ok
  obtain ⟨_,hdr,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨id,atId,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨raw,atFn,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,body,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨e,atE,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases e with
  | builtin | main => contradiction
  | routine r =>
    obtain ⟨_,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨len,all⟩ := positions body
    have rows : Rows p ds := ⟨len,by simpa only [Nat.zero_add] using all⟩

    have test : unit raw r.fn = true ∧ closed (ds.map erase) = true ∧ closedCalls (ds.map erase) id = true ∧
        ds.all balanced = true ∧ ds.all OpenBoxes.eligible = true ∧ ds.all (item ds) = true := by
      simpa [guard,Bool.and_eq_true,and_assoc] using h
    obtain ⟨yes,clean,calls,owners,paired,mixed⟩ := test
    refine ⟨by simpa [guard] using hdr,rows,clean,owners,paired,mixed,id,raw,r,atId,atFn,atE,yes,?_,calls⟩
    simp only [unit,Bool.and_eq_true] at yes
    have arity : r.fn.base.arity = 0 := eq_of_beq yes.1.1.2
    have empty := List.isEmpty_iff.mp yes.1.2
    exact ⟨[],rfl,arity.symm,by simp,by simp [clauses,empty]⟩

theorem linked (ok : Accepted p ds) (atFn : (ds.map erase)[i]? = some (.proc f))
    (hit : c.step ∈ f.steps) :
    p.entry ≠ some c.callee ∧ ∃ g, (ds.map erase)[c.callee]? = some (.proc g) ∧
      c.dst.isSome = g.returnsWord ∧ Owned.legal f.mutable g.params c.args c.dst = true := by
  obtain ⟨main,_,_,start,_,_,_,_,checked⟩ := ok.main
  have all : f.steps.all (OpenLoans.links (ds.map erase) main f) = true :=
    List.all_eq_true.mp checked _ (List.mem_of_getElem? atFn)
  have test := List.all_eq_true.mp all _ hit
  rw [OpenLoans.Site.step,OpenLoans.links,Bool.and_eq_true] at test
  refine ⟨by rw [start]; exact fun eq => (bne_iff_ne.mp test.1) (Option.some.inj eq).symm,?_⟩
  obtain ⟨_,result⟩ := test
  split at result
  · rename_i g source
    exact ⟨_,source,by simpa [Bool.and_eq_true] using result⟩
  · contradiction


def Source (p : Schema.Program) (ds : Linear.Table) :=
  ∀ i r, ds[i]? = some (.routine r) → ∃ raw, p.fns[i]? = some raw ∧
    procedure p i raw = some r ∧ r.fn.params = raw.params.map Schema.Param.mode ∧
    ∀ c : OpenLoans.Site, c.step ∈ r.fn.steps → Original (mask r) raw c

theorem source (rows : Rows p ds) : Source p ds := by
  intro id fn found
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
  rw [rows.1] at lt
  have raw := List.getElem?_eq_getElem lt
  obtain ⟨entry,atId,parsed⟩ := rows.2 id _ raw
  cases Option.some.inj (atId.symm.trans found)

  rw [decodeAt] at parsed
  split at parsed
  · split at parsed <;> cases parsed
  obtain ⟨r,read,h⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨_,cert,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  have yes : aligned (mask fn) p.fns[id] fn.fn = true := by simpa [guard] using cert
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
  refine ⟨_,raw,read,yes.1,?_⟩
  rintro ⟨i,d,j,args⟩ hit
  exact roots (of_decide_eq_true (yes.2 _ hit))

theorem recover (hit : (ds.map erase)[i]? = some (.proc f)) :
    ∃ r, ds[i]? = some (.routine r) ∧ f = r.fn := by
  rw [List.getElem?_map] at hit
  cases h : ds[i]? with
  | none => simp [h] at hit
  | some e =>
    cases e <;> simp [h,erase] at hit
    exact ⟨_,rfl,hit.symm⟩

#print axioms recover
#print axioms source
#print axioms positions
#print axioms inspected
#print axioms linked
end Makoto.S1.Linear.Combined
