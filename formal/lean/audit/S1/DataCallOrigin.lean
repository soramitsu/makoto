import DataCallOriginControl
import DataCallOriginFrames

/-! The enclosing body of a statement is recoverable at every cut of
    the ordinary machine, even in callees and after returning to callers.
    No site catalog, static annotation, or path assertion is needed. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Origin
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Program} {entry f : Func} {fid n : Nat} {args : List Value}
  {b : Budget} {m : Store} {c z : Config Window} {s t : State}
  {w next : Window} {x : Stmt} {k : Spine Window} {input : Oracle}

theorem along (form : Form p c) (align : Aligned c t) (both : Synced b c t)
    (path : Live machine engine p entry b n c t z s) : Form p z ∧ Aligned z s := by
  induction path with
  | here => exact ⟨form,align⟩
  | more go _ ih => exact ih (stepForm form) (stepAligned align both go) (synced both go)

theorem trace (begins : Begins p fid args b entry c m)
    (path : Live machine engine p entry b n c (boot entry fid m b input) z s) :
    Form p z ∧ Aligned z s := by
  have first := begins.2.2.1
  have both := bootSynced (f := entry) (m := m) (input := input) begins.1 first
  simp only [beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at first
  obtain ⟨f,here,code,body,rfl⟩ := first
  refine along ?_ ?_ both path
  · exact ⟨opened ⟨f,here,body⟩,by simp⟩
  · rfl

theorem enclosing (begins : Begins p fid args b entry c m)
    (path : Live machine engine p entry b n c (boot entry fid m b input) z s)
    (top : z.live.stack = .block w::k) (found : machine.fetch w = some (x,next)) :
    ∃ f body, p.fns[s.live.fid]? = some f ∧ f.body = some body ∧ x ∈ statements body := by
  obtain ⟨⟨⟨root,⟨f,here,body⟩,stack⟩,_⟩,align⟩ := trace begins path
  rw [current align] at here
  rw [top] at stack
  exact ⟨f,root,here,body,(fetched (cons.mp stack).1 found).1⟩

theorem reached (begins : Begins p fid args b entry c m)
    (path : Live machine engine p entry b n c (boot entry fid m b input) z s)
    (top : z.live.stack = .block w::k) (found : machine.fetch w = some (x,next))
    (here : p.fns[s.live.fid]? = some f) :
    ∃ body, f.body = some body ∧ x ∈ statements body := by
  obtain ⟨g,body,index,source,mem⟩ := enclosing begins path top found
  cases Option.some.inj (index.symm.trans here)
  exact ⟨body,source,mem⟩

theorem fromBytes {bytes : List UInt8} {fuel : Nat} {code : Block}
    (read : decodeAt fuel bytes = some p) (ok : accepts places p = true)
    (index : p.fns[fid]? = some entry) (body : entry.body = some code)
    (good : Static.Admissible p entry args) (depth : 0 < b.depth) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ∃ c m, Begins p fid args b entry c m ∧
      ∀ input n z s w k x next,
        Live machine engine p entry b n c (boot entry fid m b input) z s →
        z.live.stack = .block w::k → machine.fetch w = some (x,next) →
        ∃ f body, p.fns[s.live.fid]? = some f ∧ f.body = some body ∧ x ∈ statements body := by
  obtain ⟨m,begins⟩ := begun (checkedAll ok _ _ index (by rw [body]; rfl)) index body good depth
  exact ⟨uniqueAt read,_,m,begins,fun _ _ _ _ _ _ _ _ => enclosing begins⟩

#print axioms trace
#print axioms enclosing
#print axioms reached
#print axioms fromBytes

end Makoto.S1.Raw.Full.Calls.Separation.Origin
