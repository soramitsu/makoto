import StatsCounterGenerate

/-! A checked constructor call followed by an arbitrary nonempty sequence
    of checked exclusive calls and ghost assertions yields an ordinary
    body-rule proof. A caller needs no extra facts about either callee. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Counter
open Schema
open StatsRefinement (Layout maximum)
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable [Meaning] {p : Program} {f : Func} {l : Layout} {i : Nat}
variable {r s : Int} {code : Block} {rows : List Row} {w : Window} {d : Store}

/-- The actual field values at a reached assertion are observable via
    the current locals. This argument feeds the check at the ghost step. -/
private theorem observe {Q : Store → Value → Prop} {L : Logic p f Q}
    {next : Window} {n site : Nat} {sp : Span} {e : Spec}
    (found : machine.fetch w = some (⟨.Ghost (.Assert e .Auto),site,sp⟩,next))
    (proven : ∀ old current, current 1 = image (slot d 1) →
      (mean p ⟨current,old,.unit,fun _ => .unit⟩ e).yes)
    (later : (mean p ⟨fun k => image (slot d k),inputs [],.unit,fun _ => .unit⟩ e).yes →
      ∀ m, L.Go m [.block next] d) :
    L.Go n [.block w] d := by
  have step : Calls.inside f d (.Ghost (.Assert e .Auto)) = .ok {data := d} := rfl
  refine instruct found (by simp) (by simp [step]) ?_
    (by intro delta v ran eq; rw [step] at ran; cases ran; cases eq)
  intro change ok _ _
  rw [step] at ok
  cases ok
  exact ⟨[.block next],rfl,fun m _ => later (proven _ _ rfl) m⟩

theorem resume {Q : Store → Value → Prop} (L : Logic p f Q)
    (recog : StatsRefinement.recognize p i = some l)
    (done : ∀ u, Q u unit)
    (tape : Trace p f l i r s code rows)
    (rest : machine.rest w = code)
    (within : ∀ j ∈ calleesIn code, L.may j)
    (old : d.locals[1]? = some (StatsRefinement.value l r s))
    (valid : StatsRefinement.Valid p i (StatsRefinement.value l r s)) :
    ∀ n, L.Go n [.block w] d := by
  induction tape generalizing w d with
  | done =>
    obtain ⟨next,found,_⟩ := viewed rest
    have ret : Calls.inside f d (.Return none) = .ok {data := d,result := some unit} := rfl
    intro n
    refine instruct found (by simp) (by simp [ret]) ?_ ?_
    · intro change ok no; rw [ret] at ok; cases ok; cases no
    · intro change v ok some _; rw [ret] at ok; cases ok; cases some; exact done d
  | @more r s a b j site check m n sp sq e xs g tail index diff known left right truth _ ih =>
    obtain ⟨next,found,remaining⟩ := viewed rest
    obtain ⟨last,ghost,after⟩ := viewed remaining
    have may := within j (by simp [calleesIn,callees])
    have mayTail : ∀ k ∈ calleesIn xs, L.may k :=
      fun k inside => within k (by simp [calleesIn,callees,inside])
    intro fuel
    refine exchange L found index may diff recog known old valid left right ?_
    intro t slots good _ _ _ n'
    have bound := (List.getElem?_eq_some_iff.mp old).choose
    have atRoot : t.locals[1]? = some (updated l r s a b) := by simp [slots,bound]
    refine observe ghost ?_ (fun _ => ih after mayTail atRoot good)
    intro old' current eq
    apply truth
    simpa [slot,atRoot] using eq

theorem rule (ok : generate p f = some rows) : Composed.BodyRule p f := by
  obtain ⟨h,read,valid,noPost,_,tape⟩ := generated ok
  intro Q L code args body _ suits _ post _ within _ n
  have ck := Consumer.checked read
  have inputs : args = [] := by simpa [ck.params] using suits.count
  subst args
  have done : ∀ u, Q u unit := fun u => post u unit (by simp [Promises,Post,noPost])
  refine Consumer.binding L read valid body within ?_ n
  intro w rest may real d here _ n'
  exact resume L (StatsConstructor.checked ck.read).recognized done tape rest may
    (by rw [here]; rfl) real n'

end Makoto.S1.Raw.Full.Goal.Package.Counter
