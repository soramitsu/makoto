import LinearDecode
import LinearFrame
import MutRelease

/-! Both the validity proof and the ownership proof concern the same
table, projected from the complete canonical Core. Every private
procedure is checked, even when main never calls it. -/
namespace Makoto.S1.Linear
open Windows Bridge

variable {p : Schema.Program} {ds : Linear.Table} {i : Nat} {r : Routine}
    {inv : Inventory} {bytes : CoreBytes.Bytes}

private theorem table_ok (seen : interpret p = some ds) :
    (p.fns.zipIdx.mapM (fun (f,id) => translate p id f) = some ds) ∧ ds.all balanced = true := by
  unfold interpret at seen
  obtain ⟨_,_,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,read,seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,ok,seen⟩ := Option.bind_eq_some_iff.mp seen
  cases seen
  simp [guard] at ok
  exact ⟨read,List.all_eq_true.mpr ok.2⟩

private theorem map_at {fs : List (Schema.Func × Nat)}
    (done : fs.mapM (fun (f,id) => translate p id f) = some ds) :
    fs.length = ds.length ∧ ∀ (j : Nat) f id, fs[j]? = some (f,id) →
      ∃ item, ds[j]? = some item ∧ translate p id f = some item := by
  induction fs generalizing ds with
  | nil =>
    cases done
    exact ⟨rfl,by simp⟩
  | cons a fs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at done
    obtain ⟨b,head,bs,tail,rfl⟩ := done
    obtain ⟨count,all⟩ := ih tail
    refine ⟨by simp [count],?_⟩
    rintro (_|j) f id index
    · cases index
      exact ⟨_,rfl,head⟩
    · exact all _ _ _ index

theorem coverage (h : interpret p = some ds) :
    p.fns.length = ds.length ∧ ∀ j f, p.fns[j]? = some f →
      ∃ item, ds[j]? = some item ∧ translate p j f = some item := by
  obtain ⟨length,all⟩ := map_at (table_ok h).1
  refine ⟨by simpa using length,?_⟩
  intro j f hit
  exact all j f j (by simp [List.getElem?_zipIdx,hit])

theorem checked (h : interpret p = some ds) (item : ds[i]? = some (.routine r)) :
    check r.plan [] r.start = some none :=
  beq_iff_eq.mp (List.all_eq_true.mp (table_ok h).2 _ (List.mem_of_getElem? item))

theorem projected (h : CoreBytes.Projected bytes decode ds) :
    ∃ program, CoreBytes.Projected bytes Schema.decode program ∧
      interpret program = some ds ∧ program.fns.length = ds.length := by
  obtain ⟨depth,j,bytes,ok⟩ := h
  obtain ⟨program,seen,done⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨program,⟨depth,j,bytes,seen⟩,done,(coverage done).1⟩

structure Verified (ds : Linear.Table) : Prop where
  payload : Correct (Mutable.program (ds.map erase))
  owners : ∀ {i : Nat} {r : Routine} {s t : Frame} {x : Flow Unit}, ds[i]? = some (.routine r) → Owns r.start s →
    Walk r.plan s t x → x = .cut ∨ x = .ret () ∧ ∀ j, t j = none

theorem released (source : CoreBytes.Projected bytes decode ds)
    (matched : Mutable.Matches (ds.map erase) inv) (valid : Valid inv.goals) :
    ∀ q, CoreBytes.Projected bytes decode q → Verified q := by
  intro q read
  cases source.unique read
  obtain ⟨_,_,interpreted,_⟩ := projected source
  exact ⟨Mutable.correct matched valid,fun site => drained (checked interpreted site)⟩

theorem from_words (v : Verified ds) (site : ds[i]? = some (.routine r))
    (s : State) (ready : Ready r.start s) {t : Frame} {x : Flow Unit}
    (run : Walk r.plan (project r.start s) t x) :
    x = .cut ∨ x = .ret () ∧ ∀ j, t j = none :=
  v.owners site (project_owns ready) run

namespace Controls

private def takeBoth := Plan.atom (.send [0,1] (some 2))
private def drop (i : Nat) := Plan.atom (.drop i)
private def move (i j : Nat) := Plan.atom (.move i j)
private def run (a : Plan) := check (.seq a .finish) [] [0,1]

theorem transfers :
    run (.seq takeBoth (drop 2)) = some none ∧
    run (.seq (move 0 2) (.seq (move 1 0) (.seq (drop 0) (drop 2)))) = some none ∧
    run (.seq (move 0 1) (drop 1)) = none ∧
    run (.seq (move 0 2) takeBoth) = none ∧
    run (.seq (drop 0) (drop 0)) = none ∧
    run (.seq (drop 0) takeBoth) = none ∧
    run (.atom (.send [0,0,1] none)) = none ∧
    run (drop 0) = none := by decide +kernel

private def swap := Plan.seq (move 0 2) (.seq (move 1 0) (move 2 1))

theorem control :
    run (.seq (.either swap idle) (.seq (drop 0) (drop 1))) = some none ∧
    run (.seq (.either (drop 0) idle) (drop 1)) = none ∧
    run (.seq (.loop swap) (.seq (drop 0) (drop 1))) = some none ∧
    run (.seq (.loop (drop 0)) (.seq (drop 0) (drop 1))) = none ∧
    run (.seq (.loop (.seq (drop 1) (.brk 0))) (drop 0)) = none ∧
    run (.loop (.seq (move 1 2) (.cont 0))) = none ∧
    run (.loop (.loop (.seq (move 1 2) (.cont 1)))) = none := by decide +kernel

-- Recompute sites on every edit. Missing cleanup must be detected by
-- ownership, not as a gap in statement numbering.
private def keep (ops : List Schema.StmtKind) : Schema.Func :=
  let span : Schema.Span := ⟨0,0,1⟩
  let box := Schema.Ty.Box (.Int .U32)
  {
    name := ⟨"test","keep"⟩, isPublic := false, test := false, inlineAlways := false
    clearRegisters := false
    contractCases := [], params := [⟨0,.Value⟩,⟨1,.Value⟩], ret := box
    locals := [⟨.Source "x" 0,box,false,false,span⟩,⟨.Source "y" 0,box,false,false,span⟩,
               ⟨.Source "z" 0,box,false,true,span⟩]
    requires := [], ensures := [], traitContract := none, decreases := [], effects := []
    body := some (ops.zipIdx.map fun (op,i) => ⟨op,i,span⟩)
    intrinsic := none, mayDiverge := false, span }

private def accepts (ops : List Schema.StmtKind) : Bool :=
  let f := keep ops
  let p : Schema.Program := ⟨"pkg",[],[],[],[],[],[f],[],none⟩
  match translate p 5 f with
  | some item => balanced item
  | none => false

theorem malformed :
    let bind := Schema.StmtKind.Let 2 (.Use (.Move 0))
    let free := Schema.StmtKind.Drop ⟨2,[]⟩
    let store := Schema.StmtKind.Assign ⟨2,[]⟩ (.Move 1)
    let ret := Schema.StmtKind.Return (some (.Move 2))
    accepts [bind,free,store,ret] = true ∧
    accepts [.Let 2 (.Use (.Copy 0)),free,store,ret] = false ∧
    accepts [bind,.Drop ⟨0,[]⟩,store,ret] = false ∧
    accepts [bind,free,free,store,ret] = false ∧
    accepts [bind,free,.Assign ⟨2,[]⟩ (.Move 0),ret] = false ∧
    accepts [bind,free,store,.Return (some (.Move 1))] = false ∧
    accepts [bind,free,store,.Return (some (.Copy 2))] = false ∧
    accepts [bind,store,ret] = false ∧
    accepts [bind,.Return (some (.Move 1))] = false := by
  decide +kernel

private def mixed : Schema.Func :=
  let f := keep []
  let span : Schema.Span := ⟨0,0,1⟩
  let box := Schema.Ty.Box (.Int .U32)
  { f with params := [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩]
           locals := [⟨.Source "x" 0,box,false,false,span⟩,
                      ⟨.Source "n" 0,.Int .U32,false,false,span⟩,
                      ⟨.Source "y" 0,box,false,false,span⟩] }

theorem positions :
    let args : List Schema.Arg := [.Value (.Move 2),.Value (.Copy 1),.Value (.Move 0)]
    let ok := args.zipIdx.mapM (actual mixed mixed)
    ownerArgs mixed = [0,2] ∧
    ok.map (fun ys => ys.flatMap Prod.snd) = some [2,0] ∧
    (actual mixed mixed (.Value (.Move 1),0)).isNone = true ∧
    (actual mixed mixed (.Value (.Copy 2),0)).isNone = true ∧
    (actual mixed mixed (.Value (.Move 0),1)).isNone = true := by decide +kernel

end Controls
end Makoto.S1.Linear
