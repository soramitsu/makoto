import OpenLoansPaths

/-! Cross-check each interpreted call against the original argument list at
its exact statement index in the decoded Core. The preorder index covers
the branch and loop syntax of the mutable decoder. -/
namespace Makoto.S1.Mutable.OpenLoans
open Bridge Emit Owned
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


mutual
  def lines : List Schema.Stmt → List Schema.Stmt
    | [] => []
    | s :: ss => line s ++ lines ss
  termination_by structural xs => xs

  def line : Schema.Stmt → List Schema.Stmt
    | ⟨k,i,span⟩ => ⟨k,i,span⟩ :: nested k
  termination_by structural s => s

  def nested : Schema.StmtKind → List Schema.Stmt
    | .If _ a b => lines a ++ lines b
    | .While h _ _ _ b _ => lines h ++ lines b
    | _ => []
  termination_by structural k => k
end

def rawCall (ss : List Schema.Stmt) (i : Nat) : Option Site := do
  let ⟨.Call d (.Fn j) args [],s,_⟩ ← ss[i]? | none
  return ⟨s,d,j,← args.mapM Owned.decode⟩

def sameCall (ss : List Schema.Stmt) : Step → Bool
  | .call i d j args => decide (rawCall ss i = some ⟨i,d,j,args⟩)
  | _ => true

def aligned (raw : Schema.Func) (f : Fn) :=
  decide (f.params = raw.params.map Schema.Param.mode) &&
    f.steps.all (sameCall (lines (raw.body.getD [])))

def decodeAt (p : Schema.Program) (id : Nat) (raw : Schema.Func) : Option Entry := do
  let e ← translate {p with entry := none} id raw
  match e with
  | .proc f =>
    guard (aligned raw f)
    return e
  | _ => return e

theorem aligned_row {p : Schema.Program} {id : Nat} {raw : Schema.Func} {f : Fn}
    (ok : decodeAt p id raw = some (.proc f)) :
    translate {p with entry := none} id raw = some (.proc f) ∧
    f.params = raw.params.map Schema.Param.mode ∧
    ∀ c : Site, c.step ∈ f.steps →
      rawCall (lines (raw.body.getD [])) c.site = some c := by
  obtain ⟨e,read,h⟩ := Option.bind_eq_some_iff.mp ok
  cases e with
  | main | builtin => cases h
  | proc a =>
    change (guard (aligned raw a) >>= fun _ => some (Entry.proc a)) = some (.proc f) at h
    obtain ⟨_,cert,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    have yes : aligned raw f = true := by simpa [guard] using cert
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
    refine ⟨read,yes.1,?_⟩
    rintro ⟨i,d,j,args⟩ hit
    exact of_decide_eq_true (yes.2 _ hit)

theorem root_arg (a : Schema.Arg) (i : Nat) :
    Owned.decode a = some ⟨.RefMut,.reg i⟩ ↔ a = .Mut ⟨i,[]⟩ := by
  constructor
  · intro ok
    unfold Owned.decode at ok
    split at ok
    · cases ok
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
    · cases ok; rfl
    · cases ok
    · contradiction
  · rintro rfl; rfl

theorem argument_roots {raw : List Schema.Arg} {args : List Actual}
    (ok : raw.mapM Owned.decode = some args) :
    raw.length = args.length ∧ ∀ k i, (k,i) ∈ edits args ↔ raw[k]? = some (.Mut ⟨i,[]⟩) := by
  induction raw generalizing args with
  | nil =>
    simp only [List.mapM_nil,pure,Option.some.injEq] at ok
    cases ok
    exact ⟨rfl,fun k i => by simp [edit_iff]⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,hb,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    obtain ⟨len,step⟩ := ih hb
    refine ⟨by simp [len],?_⟩
    intro k i
    cases k with
    | zero => simp only [edit_iff,List.getElem?_cons_zero,← ha,root_arg,Option.some.injEq]
    | succ j => simpa [edit_iff] using step j i

def Original (raw : Schema.Func) (c : Site) :=
  ∃ ss args span, raw.body = some ss ∧
    (lines ss)[c.site]? = some ⟨.Call c.dst (.Fn c.callee) args [],c.site,span⟩ ∧
    args.mapM Owned.decode = some c.args ∧ args.length = c.args.length ∧
    ∀ k i, (k,i) ∈ edits c.args ↔ args[k]? = some (.Mut ⟨i,[]⟩)

theorem original_call {raw : Schema.Func} {c : Site}
    (ok : rawCall (lines (raw.body.getD [])) c.site = some c) : Original raw c := by
  obtain ⟨s,hit,h⟩ := Option.bind_eq_some_iff.mp ok
  cases body : raw.body with
  | none => simp [body,lines] at hit
  | some ss =>
    simp only [body,Option.getD_some] at hit
    split at h
    · rename_i _ _ _ _ _
      obtain ⟨v,parsed,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      exact ⟨ss,_,_,body,hit,parsed,argument_roots parsed⟩
    · contradiction

#print axioms aligned_row
#print axioms root_arg
#print axioms argument_roots
#print axioms original_call
end Makoto.S1.Mutable.OpenLoans
