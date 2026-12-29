import HostCellPrefixControl

/-! A body visit pays for the bounds check, the load, the comparison,
    the branch and the three index-update instructions. Its first three
    operations also cover the last visit before exhaustion. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {f : Func} {o : Parser.Result}
    {lower : List (Raw.Frame Raw.Window)} {n t i : Nat} {m v : Mem}
    {h : Layout} {xs : List Int} {k j : Tail}

variable {op : StmtKind} {code : Raw.Block} {b : Bool} {yes no : Raw.Block}
    {cond : Schema.Operand}

theorem At.advance (run : At p f o lower t (.block ⟨code,i⟩ :: k) m)
    (room : t < 64) (eff : HostLive.Machine.perform p m op = .ok {data := v})
    (hit : code[i]?.map (·.kind) = some op)
    (simple : ∀ z l, Raw.plan p {} ⟨op,z,l⟩ = .next) :
    At p f o lower (t+1) (.block ⟨code,i+1⟩ :: k) v := by
  obtain ⟨⟨_,_,_⟩,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  refine run.pay room eff found rfl ?_
  simp only [simple]
  exact ⟨rfl,rfl⟩

theorem At.choose (run : At p f o lower t (.block ⟨code,i⟩ :: k) m)
    (room : t < 64) (eff : HostLive.Machine.perform p m (.If cond yes no) =
      .ok {data := m,advice := {condition := b}})
    (hit : code[i]?.map (·.kind) = some (.If cond yes no)) :
    At p f o lower (t+1)
      (.block ⟨if b then yes else no,0⟩ :: .block ⟨code,i+1⟩ :: k) m := by
  obtain ⟨⟨_,_,_⟩,found,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact run.pay room eff found rfl ⟨rfl,rfl⟩

structure Index (p : Schema.Program) (f : Func) (m : Mem) (xs : List Int) (i : Nat) : Prop extends Slots p f m where
  bytes : slot m 0 = some (EchoParse.input xs)
  limit : slot m 1 = some (word 4096)
  value : slot m 2 = some (word i)

theorem Index.keep {j : Nat} {x : Raw.Full.Value} (ok : Index p f m xs i)
    (big : 2 < j) (free : x.owners = []) : Index p f (change m j x) xs i :=
  ⟨ok.toSlots.set free _,(other (by omega : j ≠ 0)).trans ok.bytes,
   (other (by omega : j ≠ 1)).trans ok.limit,(other (by omega : j ≠ 2)).trans ok.value⟩

theorem Index.marked (ok : Index p f m xs i) : Index p f (mark m i xs) xs i := by
  have s := ok.keep (by decide : 2 < 7) (EchoReceive.numberFree i .Usize)
  exact ⟨ok.toSlots.marked i xs,s.bytes,s.limit,s.value⟩

def mid (h : Layout) (i : Nat) : Tail :=
  .block ⟨h.body,i⟩ :: .loop h.frame.loop .body false :: h.frame.outer

def again (h : Layout) : Tail := .loop h.frame.loop .top false :: h.frame.outer

theorem probe (ok : Index p f m xs i) (run : At p f o lower t (mid h 0) m)
    (inside : i < xs.length) (miss : 10 ∉ xs) (room : t+3 ≤ 64) :
    ∃ u, At p f o lower (t+3) (mid h 3) u ∧ Index p f u xs i ∧ slot u 9 = some (bit false) := by
  have read : xs[i]? = some xs[i] := List.getElem?_eq_getElem inside
  have notLF : xs[i] ≠ 10 := fun eq => miss (eq ▸ List.getElem_mem inside)
  unfold mid at run
  have first := run.advance (by omega) (ok.checked ok.bytes ok.value inside) rfl (fun _ _ => rfl)
  have next := first.advance (by omega) (ok.loaded ok.bytes read) rfl (fun _ _ => rfl)
  have got := ok.marked.here (by decide : 2 ≤ 8) (by decide) (number xs[i] .U8)
  have checked := ok.marked.keep (by decide : 2 < 8) (EchoReceive.numberFree xs[i] .U8)
  have test := next.advance (by omega) (checked.testByte got notLF) rfl (fun _ _ => rfl)
  exact ⟨_,test,checked.keep (by decide) (bitFree _),checked.here (by decide) (by decide) _⟩

theorem visit (ok : Index p f m xs i) (run : At p f o lower t (mid h 0) m)
    (inside : i < xs.length) (miss : 10 ∉ xs) (small : i < 4096) (room : t+7 ≤ 64) :
    ∃ u, At p f o lower (t+7) (again h) u ∧ Index p f u xs (i+1) := by
  obtain ⟨a,partialRun,first,flag⟩ := probe ok run inside miss (by omega)
  unfold mid at partialRun
  have branch := partialRun.choose (by omega) (first.choose flag h.hit []) rfl
  have popped := branch.pop rfl
  have saved := popped.advance (by omega) (first.save first.value) rfl (fun _ _ => rfl)
  have kept := first.keep (by decide : 2 < 11) (EchoReceive.numberFree i .Usize)
  have before := first.here (by decide : 2 ≤ 11) (by decide) (word i)
  have sum := saved.advance (by omega) (kept.add before small) rfl (fun _ _ => rfl)
  have after := kept.here (by decide : 2 ≤ 12) (by decide) (word (i+1))
  have old := kept.keep (by decide : 2 < 12) (EchoReceive.numberFree (i+1 : Nat) .Usize)
  have written := sum.advance (by omega) (old.saveNew after) rfl (fun _ _ => rfl)
  have back := written.pop rfl
  refine ⟨_,back.step (a := {}) rfl rfl ⟨rfl,rfl⟩,old.set (EchoReceive.numberFree ..) 2,
    (other (by decide : 2 ≠ 0)).trans old.bytes,(other (by decide : 2 ≠ 1)).trans old.limit,
    old.here (by decide) (by decide) _⟩

#print axioms At.advance
#print axioms At.choose
#print axioms probe
#print axioms visit
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
