import audit.NativeProof.StorageColumns
import audit.NativeProof.SchedulerGoal

namespace NativeProof.Scheduler
open Prefix StorageColumns TranslateRoots

def AtomRows (used : Nat) (g : Graph) : Prop :=
  ∀ (i : Nat) (r : Row), g[i]? = some (ScalarNodes.Node.atom r) → StorageColumns.Built used r

def MarkRows (used : Nat) (rs : Marks) : Prop :=
  ∀ m ∈ rs, StorageColumns.Built used m.1

def OutputRows (used : Nat) (out : Branches) : Prop :=
  ∀ b ∈ out, ∀ r ∈ b, StorageColumns.Built used r

structure Stored (used : Nat) (v : Semantic) : Prop where
  marks : ∀ c ∈ v.1, MarkRows used c.marks
  output : OutputRows used v.2

theorem render_built {r : Row} (row : StorageColumns.Built n r) (p : Bool) :
    StorageColumns.Built n (render actual r (mark actual p)) := by
  cases p with
  | true => exact row
  | false =>
    have eq : render actual r (mark actual false) = (fun j => if j = 0 then -1 - r j else -(r j)) := by
      funext j
      cases j <;> rfl
    exact eq ▸ row.complement

theorem materialized {rs : Marks} (h : MarkRows used rs) :
    ∀ r ∈ materialize actual rs, StorageColumns.Built used r := by
  intro r hr
  obtain ⟨⟨old,p⟩,mem,rfl⟩ := List.mem_map.mp hr
  exact render_built (h (old,p) mem) p

private theorem marked (h : MarkRows used rs) (row : StorageColumns.Built used r) (p : Bool) :
    MarkRows used (rs ++ [(r,p)]) := by
  intro z hz
  rcases List.mem_append.mp hz with zmem | zmem
  · exact h z zmem
  · have eq : z = (r,p) := List.mem_singleton.mp zmem
    cases eq; exact row

theorem stored_step (e : Event g) (v w : Semantic) (atoms : AtomRows used g)
    (before : Stored used v) (done : commit e v = some w) : Stored used w := by
  rcases v with ⟨st,bs⟩
  cases st with
  | nil => simp [commit] at done
  | cons c tail =>
    have head := before.marks c List.mem_cons_self
    have rest : ∀ k ∈ tail, MarkRows used k.marks := fun k hk => before.marks k (List.mem_cons_of_mem _ hk)
    have emitted := before.output
    rw [commit_tick] at done
    cases e with
    | admin => cases done; exact before
    | record i r atNode =>
      cases got : c.known i with
      | none => simp [Event.action,tick,got] at done
      | some p =>
        simp [Event.action,tick,got] at done; subst w
        exact ⟨List.forall_mem_cons.mpr ⟨marked head (atoms i r atNode) p,rest⟩,emitted⟩
    | visit i node atNode =>
      cases act : Worklist.step c.known (ScalarConstruction.gateOf i node) <;>
        simp [Event.action,tick,act] at done <;> subst w
      · exact ⟨rest,emitted⟩
      · exact ⟨List.forall_mem_cons.mpr ⟨head,rest⟩,emitted⟩
    | fork i b =>
      simp [Event.action,tick] at done; subst w
      exact ⟨List.forall_mem_cons.mpr ⟨head,List.forall_mem_cons.mpr ⟨head,rest⟩⟩,emitted⟩
    | emit why =>
      simp [Event.action,tick,prefix_kept] at done; subst w
      refine ⟨rest,?_⟩
      intro b hb
      rcases List.mem_append.mp hb with prior | added
      · exact emitted b prior
      · have eq : b = materialize actual c.marks := List.mem_singleton.mp added
        cases eq; exact materialized head

theorem stored_drain (g : Graph) (h : Hints) (width fuel : Nat) (s : State) (out : Branches)
    (atoms : AtomRows used g) (before : Stored used s.view)
    (done : run g h width fuel s = .complete out) : OutputRows used out := by
  induction fuel generalizing s with
  | zero => cases done
  | succ fuel ih =>
    obtain ⟨x,stack,bs⟩ := s
    cases cursors : x.cursors with
    | nil =>
      cases stack with
      | nil => simp [run,cursors] at done; subst out; exact before.output
      | cons => simp [run,cursors] at done
    | cons c rest =>
      cases stack with
      | nil => simp [run,cursors] at done
      | cons top tail =>
        cases command : choose g h width x c rest top bs.length with
        | reject => simp [run,cursors,command] at done
        | go evt ctl =>
          cases next : commit evt (top::tail,bs) with
          | none => simp [run,cursors,command,next] at done
          | some v =>
            apply ih ⟨ctl,v⟩ (stored_step evt _ _ atoms before next)
            simpa [run,cursors,command,next] using done

theorem all_emitted (g : Graph) (roots : List (Nat × Bool)) (cuts : Cuts) (h : Hints)
    (width fuel : Nat) (atoms : AtomRows used g) (out : Branches)
    (done : beginRun g roots cuts h width fuel = .complete out) : OutputRows used out := by
  cases initial : InitialCase.initialState g roots with
  | none => simp [beginRun,initial] at done; subst out; simp [OutputRows]
  | some s =>
    apply stored_drain g h width fuel ⟨{cursors :=
      [⟨(((InitialCase.constants g ++ roots).map Prod.fst).eraseDups).reverse,[],[],none⟩],cuts},([⟨s,[]⟩],[])⟩ out atoms
    · constructor <;> simp [MarkRows,OutputRows]
    · simpa [beginRun,initial] using done

def allocated (encounters : List Nat) : Entries := encounters.foldl allocate []

theorem layout_dense (encounters : List Nat) : dense (allocated encounters) := by
  have advance (es : List Nat) (start : Entries) (valid : dense start) :
      dense (es.foldl allocate start) := by
    induction es generalizing start with
    | nil => exact valid
    | cons j tail ih => exact ih _ (dense_allocate start j valid)
  exact advance encounters [] dense_empty

/-- The empty-success sentinel is a built constant as well. For every real
row about to be serialized, applying the exported column order preserves its
integer value at every storage valuation. -/
theorem terminal_values (g : Graph) (roots : List (Nat × Bool)) (cuts : Cuts) (h : Hints)
    (width fuel : Nat) (encounters : List Nat) (fits : (allocated encounters).length ≤ width)
    (atoms : AtomRows (allocated encounters).length g) (out : Branches)
    (done : beginRun g roots cuts h width fuel = .complete out) (storage : Row) :
    ∀ b ∈ (if out.isEmpty then [[sentinel]] else out), ∀ r ∈ b,
      value (projected (columns (allocated encounters)) r) ((columns (allocated encounters)).map storage) =
      value r ((List.range' 1 width).map storage) := by
  have emitted := all_emitted g roots cuts h width fuel atoms out done
  intro b inOut r inB
  apply stored_value (allocated encounters) width r storage (layout_dense encounters) fits
  split at inOut
  · have only := List.mem_singleton.mp inOut
    subst b
    have only := List.mem_singleton.mp inB
    subst r
    exact StorageColumns.Built.const _ (-1)
  · exact emitted b inOut r inB

/-- An encounter sequence supplies actual binder order. Every retained
column and every zero tail in the terminal matrices is derived from the graph
atoms' affine constructors and the scheduler's successful execution. -/
theorem stored_goal (g : Graph) (claim : TranslateRoots.Result) (p : Prop) (hs : List Hyp)
    (ls : List (Nat × Nat)) (cuts : Cuts) (h : Hints) (width fuel : Nat)
    (encounters : List Nat) (fits : (allocated encounters).length ≤ width)
    (atoms : AtomRows (allocated encounters).length g) (storage : Row) (m : Nat → Bool) (out : Branches)
    (goodGraph : ScalarNodes.valid (fun r => decide (0 ≤ value r ((List.range' 1 width).map storage))) m g)
    (formula : ClaimMeans m p claim) (typed : ∀ h ∈ hs, HypMeans m h) (hold : ∀ h ∈ hs, h.1)
    (lengths : ∀ l ∈ ls, m l.1 = decide (0 ≤ (l.2 : Int)))
    (done : lower g claim hs ls cuts h width fuel (columns (allocated encounters)) = .complete out)
    (refuted : Refutes ((columns (allocated encounters)).map storage) out) : p := by
  apply checked_goal g claim p hs ls cuts h width fuel _ (kept (allocated encounters).length) storage m out
    goodGraph formula typed hold lengths (projection_order _ _ (layout_dense encounters) fits) _ done refuted
  intro roots raw _ ran
  exact omitted_coefficients raw _ _ (all_emitted g roots cuts h width fuel atoms raw ran)

end NativeProof.Scheduler
