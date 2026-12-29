import HostHeapHandoffCheck

/-! The frame saved by the control machine supplies the exact cursor
    to resume. The recipient can use any checked local alias block.
    It must have discharged its own aliases on return. -/
namespace Makoto.S1.HostReserve.Shared.Handoff
open Schema Raw Full Raw.Full.SharedHeap Alias
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {f g : Func} {a : Interface} {o : Heap.Oracle}
    {last : Scope} {cell : Cell} {x y : Window} {k : Spine Window} {code rest : Block}
    {fid tick ticks frames site n i j : Nat} {sp : Span} {ids saved slots : List Nat}

theorem child (pos : machine.rest x = code ++ [⟨.Return none,site,sp⟩])
    (fit : fits p false 64 a.ty cell.value = true)
    (ok : scan p g a slots code = true)
    (safe : Good (inside f g cell n ids saved slots).mem)
    (held : Good (handles f cell n ids saved))
    (room : tick+code.length+1 ≤ ticks)
    (after : Run p f a o (pc fid y k [] (tick+code.length+1))
      (home (handles f cell n ids saved)) last ticks frames) :
    Run p f a o (pc i x [] [(pc fid y k [] tick).live] tick)
      (inside f g cell n ids saved slots) last ticks (frames+code.length+1) := by
  induction code generalizing slots tick x with
  | nil =>
    simp only [scan,List.isEmpty_iff] at ok
    subst slots
    simp only [List.nil_append] at pos
    obtain ⟨_,found,_⟩ := StaticBox.Series.head pos
    obtain ⟨ran,kept,paid⟩ := restored (g := g) held
    refine advance (mark := .ret) pos found ?_ (by simp) kept
      Alias.view.2.2.2.2 (by rw [paid]; exact List.suffix_refl _) rfl ?_ room after
    · change useFrame (restore f g (inside f g cell n ids saved []).mem) = _
      rw [ran]
      rfl
    · intro b _ time
      rw [Static.fetched' (k := []) rfl found time rfl]
      rfl
  | cons stmt rest ih =>
    obtain ⟨op,site,loc⟩ := stmt
    simp only [scan,Option.any_eq_true] at ok
    obtain ⟨more,checked,ok⟩ := ok
    simp only [List.cons_append] at pos
    obtain ⟨z,found,next⟩ := StaticBox.Series.head pos
    obtain ⟨_,plain,_,noBranch,noReturn,_⟩ :=
      Alias.progress (n := n) (ids := ids) checked fit o site loc
    obtain ⟨eff,empty⟩ := suspended (o := o) (f := f) (saved := saved) (n := n) (ids := ids) checked fit
    have kept := effectKept safe eff
    rw [List.length_cons,show tick + (rest.length+1) = tick+1+rest.length by omega] at room after
    have finish := ih (tick := tick+1) next ok kept.1 room after
    have reply := carried (f := f) (active := some g) eff (intrinsic checked) noBranch noReturn
    exact ordinary pos found reply noBranch kept Alias.view.2.2.2.2 empty plain (by omega) finish

theorem invoke (pos : machine.rest x = ⟨pass i j,site,sp⟩::rest)
    (found : machine.fetch x = some (⟨pass i j,site,sp⟩,y))
    (fit : fits p false 64 a.ty cell.value = true)
    (safe : Good (handles f cell n ids slots))
    {body : Nat} (ok : send p f a slots i j = some body)
    (room : tick+1+body ≤ ticks)
    (after : Run p f a o (pc fid y k [] (tick+1+body))
      (home (handles f cell n ids (slots.erase j))) last ticks frames) :
    Run p f a o (pc fid x k [] tick)
      (home (handles f cell n ids slots)) last ticks (frames+body+1) := by
  obtain ⟨on,_,g,code,ret,ep,fn,_,_,_,space,body,check,rfl⟩ := recipient ok
  obtain ⟨ran,kept,held,empty⟩ := pushed fn space on safe
  let start := machine.start (code ++ [⟨.Return none,ret,ep⟩])
  have pos' : machine.rest start = code ++ [⟨.Return none,ret,ep⟩] := machine.init _
  rw [← Nat.add_assoc] at room after ⊢
  have run := child (i := i) (tick := tick+1) pos' fit check kept.1 held room after
  refine advance (s := home (handles f cell n ids slots)) (mark := .call)
    pos found ?_ (by simp [pass]) kept Alias.view.2.2.2.2 ?_ rfl ?_ (by omega) run
  · change useFrame (push p f (handles f cell n ids slots) i j) = _
    rw [ran]
    rfl
  · change (handles f cell n ids slots).data.store.retired <:+ _
    rw [empty]
    exact List.nil_suffix
  · intro b depth time
    rw [Static.fetched' (k := k) rfl found time rfl]
    unfold pass
    rw [Calls.planCall rfl fn body]
    have low : ¬ (pc fid x k [] tick).saved.length + 1 ≥ b.depth := by
      change ¬ 0+1 ≥ b.depth
      omega
    simp only [act,low,if_false]
    rfl

#print axioms child
#print axioms invoke
end Makoto.S1.HostReserve.Shared.Handoff
