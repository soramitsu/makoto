import DataCallScanEmit
import DataCallOriginStatements

/-! Enumerate all direct calls once. Unsupported required translations
    stop the traversal, even in an untaken branch. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Scan

abbrev Node := Nat × Stmt
def nodes (p : Program) : List Node :=
  p.fns.zipIdx.flatMap fun (f,i) =>
    (Origin.statements (f.body.getD [])).map fun x => (i,x)

def one (p : Program) (n : Node) : Option (List Site) :=
  match n.2.kind with
  | .Call _ (.Fn j) xs _ => emit p n.1 n.2.site j xs
  | _ => some []

def many (p : Program) : List Node → Option (List Site)
  | [] => some []
  | x::xs => do
    let a ← one p x
    let b ← many p xs
    return a ++ b

def scan (p : Program) := many p (nodes p)

variable [Meaning] {p : Program} {f g : Func} {i j : Nat} {xs : List Arg}
    {out : List Site} {a : Site} {ns : List Node} {n : Node}

omit [Meaning] in
theorem included (ran : many p ns = some out) (mem : n ∈ ns) :
    ∃ l, one p n = some l ∧ ∀ a ∈ l, a ∈ out := by
  induction ns generalizing out with
  | nil => contradiction
  | cons x ns ih =>
    simp only [many,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ran
    obtain ⟨l,row,r,rest,rfl⟩ := ran
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,row,fun _ h => List.mem_append_left _ h⟩
    obtain ⟨_,next,sub⟩ := ih rest later
    exact ⟨_,next,fun a h => List.mem_append_right _ (sub a h)⟩

theorem correct (decl : declarations p) (ran : many p ns = some out)
    (mem : a ∈ out) (valid : ∀ q ∈ questions a, q.Valid p) : Checked a p := by
  induction ns generalizing out with
  | nil => cases ran; contradiction
  | cons x ns ih =>
    simp only [many,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ran
    obtain ⟨l,row,r,rest,rfl⟩ := ran
    rcases List.mem_append.mp mem with left | right
    · unfold one at row
      split at row
      · exact certified decl row left valid
      · cases row; contradiction
    · exact ih rest right

theorem known {body : Block} {x : Stmt} {dst : Option Nat} {ghosts : List Spec}
    {s : Store} {st : Static.St}
    (ran : scan p = some out) (here : p.fns[i]? = some f) (code : f.body = some body)
    (hit : x ∈ Origin.statements body) (kind : x.kind = .Call dst (.Fn j) xs ghosts)
    (target : p.fns[j]? = some g)
    (need : duties xs ≠ [] ∨ ∃ op, opOf g = some op ∧ demands op = true)
    (model : Static.Models p f st s) :
    ∃ a ∈ out, a.caller = i ∧ a.site = x.site ∧ a.target = j ∧ a.args = xs ∧
      ∀ h ∈ a.sym.facts, h.holds p (valuation f s xs) := by
  have member : (i,x) ∈ nodes p := by
    refine List.mem_flatMap.mpr ⟨(f,i),List.mem_zipIdx_iff_getElem?.mpr here,?_⟩
    simp only [code,Option.getD_some]
    exact List.mem_map.mpr ⟨x,hit,rfl⟩
  obtain ⟨l,row,part⟩ := included ran member
  simp only [one,kind] at row
  obtain ⟨a,mem,left,site,right,args,facts⟩ := covers here target need row
  exact ⟨a,part a mem,left,site,right,args,facts.symm ▸ knownFacts model xs⟩

#print axioms included
#print axioms correct
#print axioms known
end Scan
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
