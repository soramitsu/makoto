import ValidatorBridgePlaceRead

/-! Writes through the projection checks. A retained observation keeps
    the same tag and length. A disjoint read keeps its entire value.
    A lent container can preserve its own length, while a range names
    the changed elements themselves. -/
namespace Makoto.S1.ValidatorBridge.Paths
open Schema Raw.Full Raw.Full.Static
set_option autoImplicit false
set_option maxHeartbeats 2500000

def endsInRange (q : Place) : Bool :=
  match q.proj.getLast? with
  | some (.Range ..) => true
  | _ => false

/-- The actual retention condition in Init::clobber. -/
def retained (q r : Place) (elements : Bool) : Bool :=
  let keeps := elements && !endsInRange q
  !(mayContain q r && !(keeps && r.proj.length == q.proj.length))

/-- A range, if present, terminates the path. Only the forward
    implication needed for preserving the container is required. -/
def Terminal (q : Place) : Prop := endsInRange q = false → solo q.proj = true

def Reached (s : Store) (q : Place) (v : Value) (W : List Nat → Prop) (elements : Bool) : Prop :=
  ∀ rho, W rho → depth q elements ≤ rho.length ∧
    ∃ r y, Walk s q.localId [] v q.proj r y ∧ r <+: rho

variable {s t : Store} {q r : Place} {v w x y z new : Value} {pi rho : List Nat}
  {W : List Nat → Prop} {elements : Bool} {live bare : Prop}

theorem terminal {row : Raw.Full.Row} (found : rowAt s q = some row) : Terminal q := by
  unfold rowAt at found
  split at found
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
    obtain ⟨⟨root,path,node⟩,ok,_⟩ := found
    exact fun _ => locatedSingle ok
  · rename_i base lo hi cutPath
    simp [Terminal,endsInRange,cutEq cutPath]

theorem outside (shape : elements = true → Terminal q) (changed : Reached s q v W elements)
    (same : q.localId = r.localId) (keep : retained q r elements = true)
    (atR : Walk t q.localId [] v r.proj pi x) : ¬ Under W pi := by
  rintro ⟨rho,hit,le⟩
  obtain ⟨minSize,path,node,atQ,front⟩ := changed rho hit
  have shorter := front.trans le
  have may := contains same atQ atR shorter
  simp [retained,may] at keep
  obtain ⟨⟨elem,noRange⟩,equal⟩ := keep
  have single := shape elem noRange
  have equalPath := (common atQ atR shorter).2.1.mp equal.symm
  have len := le.length_le
  rw [← equalPath,deepWalk atQ] at len
  simp [depth,elem,single] at minSize
  omega

/-- The same property on the updated root, using its reached
    coordinates rather than assuming that the old read succeeds. -/
theorem over (changed : Changed s q W live bare (depth q elements) v w) :
    Reached s q w W elements := by
  intro path hit
  obtain ⟨low,r,y,atQ,le⟩ := changed.way path hit
  obtain ⟨z,atQ'⟩ := changed.over atQ
  exact ⟨low,r,z,atQ',le⟩

theorem observation (edit : Edit W v w) (atR : Walk t q.localId [] v r.proj pi x)
    (clear : ¬ Under W pi) :
    ∃ y, Walk t q.localId [] w r.proj pi y ∧
      y.kind = x.kind ∧ y.children.length = x.children.length ∧ tagOf y = tagOf x := by
  obtain ⟨y,after⟩ := crossed edit atR (fun p hit le => absurd ⟨p,hit,le⟩ clear)
  obtain ⟨z,seen,kind,len⟩ := alike (edit pi clear) (reads atR)
  rw [reads after] at seen
  cases seen
  exact ⟨y,after,kind,len,tagSame kind len⟩

theorem patchKeeps (atQ : Walk s q.localId [] v q.proj pi x)
    (atR : Walk t q.localId [] v r.proj rho y)
    (same : q.localId = r.localId) (keep : retained q r false = true)
    (write : patch pi v new = some w) :
    ∃ z, Walk t q.localId [] w r.proj rho z ∧
      z.kind = y.kind ∧ z.children.length = y.children.length ∧ tagOf z = tagOf y := by
  have clear : ¬ pi <+: rho := by
    intro le
    exact absurd keep (by simp [retained,contains same atQ atR le])
  exact observation (W := (· = pi)) (q := q) (r := r)
    (fun path out => patchLook write (fun le => out ⟨pi,rfl,le⟩))
    atR (by simpa [Under] using clear)

theorem patchDisjoint (atQ : Walk s q.localId [] v q.proj pi x)
    (atR : Walk t q.localId [] v r.proj rho y)
    (same : q.localId = r.localId) (far : relation q r = .disjoint)
    (write : patch pi v new = some w) : Walk t q.localId [] w r.proj rho y := by
  obtain ⟨left,right⟩ := separated far same atQ atR
  obtain ⟨z,after,unchanged⟩ := through atR write (.inl left)
  rcases unchanged with rfl|⟨suffix,eq,_⟩
  · exact after
  exact absurd ⟨suffix,eq.symm⟩ right

theorem rowKeeps {row : Raw.Full.Row} {ys : List Value} (found : rowAt s q = some row)
    (len : ys.length = row.hi - row.lo) (write : row.fill ys = some w)
    (atR : Walk t q.localId [] row.root r.proj pi x)
    (same : q.localId = r.localId) (keep : retained q r true = true) :
    ∃ z, Walk t q.localId [] w r.proj pi z ∧
      z.kind = x.kind ∧ z.children.length = x.children.length ∧ tagOf z = tagOf x := by
  have change := rowChange (bare := False) found len (fun h => h.elim) write
  exact observation (q := q) (r := r) change.edit atR
    (outside (fun _ => terminal found) change.way same keep atR)

#print axioms outside
#print axioms patchKeeps
#print axioms patchDisjoint
#print axioms rowKeeps
end Makoto.S1.ValidatorBridge.Paths
