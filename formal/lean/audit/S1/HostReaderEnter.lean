import HostReaderStep

/-! Enter a credential reader under any saved stack. Restore the
    current activation and its remaining depth when the reader returns. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Reader
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {i H : Nat} {entry f g : Func}
  {b : Raw.Budget} {root : Origin} {w : Effects.World}
  {I : Continue Window} {Q : Machine.Goal Window} {slots : List Nat}
  {obs : Machine.Obs} {args : List Full.Value} {tail body : Block} {rows : List Obligation}
  {c : Raw.Config Window} {m : Calls.State} {x next : Window} {xs : List Arg}
  {spine : Raw.Spine Window} {dst k site : Nat} {sp : Schema.Span} {R : Store → Prop}

structure Ready (p : Schema.Program) (g : Func) (body : Block) : Prop where
  fn : p.fns[6]? = some g
  ordinary : g.intrinsic = none
  params : g.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩]
  slices : ∀ j, j < 2 → ∃ d, g.locals[j]? = some d ∧ d.ty = .Slice (.Int .U8)
  bodyAt : g.body = some body
  test : accepts p body = true
  initial : ∀ {args : List Full.Value} {s : Store}, Static.Admissible p g args →
    Requires p g args → Calls.prepare p g args = some s →
    Wrapper.Pending p g args body s (fun _ => False)

theorem fromTls (bundle : TlsRows.Bundle p) (reader : TlsRows.Caller p g body rows)
    (decl : Credential.declared g = true) (test : accepts p body = true) :
    Helper p ∧ Ready p g body := by
  obtain ⟨f,code,gs,leaf⟩ := bundle.leaf
  have proof := leaf
  have ordinary : g.intrinsic = none := by
    unfold Credential.declared at decl
    exact Option.isNone_iff_eq_none.mp (decide_eq_true_eq.mp decl).2.2.1
  exact ⟨⟨f,code,gs,proof.fn,proof.decl,proof.ordinary,proof.params,proof.finite,proof.body,
    proof.checked,proof.generated,proof.valid,proof.tree,Nat.le_of_eq proof.cost⟩,
    reader.fn,ordinary,reader.params,credentialSlices decl,reader.body,test,reader.initial⟩

theorem enter (selected : selection p slots = true) (inside : 6 ∈ slots)
    (idx : p.fns[i]? = some f) (reader : Ready p g body)
    (depth : 0 < b.depth)
    (inv : Inv slots.contains root p b c m)
    (atSlot : m.live.fid = i) (top : c.live.stack = .block x :: spine)
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn k) xs [],site,sp⟩,next))
    (allowed : byCredential 6 k xs = true)
    (left : Wrapper.Pending p f args (⟨.Call (some dst) (.Fn k) xs [],site,sp⟩::tail) m.live.store R)
    (enough : c.ticks+1+17 ≤ H)
    (fresh : spent machine b c = false) (rs : Machine.Tape obs)
    (resume : ∀ s n u, n ≤ c.ticks+1+17 → Wrapper.Pending p f args tail s R →
      I ⟨{c.live with stack := .block next :: spine, waited := false},c.saved,n⟩
        {m with live := {m.live with store := s}} u) :
    localGoal p b Q (live p g I H) c
      (effectAt machine (Machine.engine obs) p entry ⟨m,w,rs⟩ c.live.stack) := by
  obtain ⟨same,a,d,rfl⟩ := credentialEdge allowed
  subst k
  have ordinary := reader.ordinary
  obtain ⟨_,slot,good⟩ := member selected inside
  rw [reader.fn] at slot
  cases slot
  apply mutableEnter selected inv reader.fn ordinary reader.bodyAt top found fresh rs
  intro vs looks back store space given typed
  have legal := credentialAdmissible reader.params reader.slices given typed
  obtain ⟨pre,delivered⟩ := Wrapper.standardCall left reader.fn ordinary rfl given
  obtain ⟨shared,target⟩ := credentialLoans reader.params given
  obtain ⟨initial,_,_,prep,_⟩ := StaticFlow.entry good reader.fn legal depth m.input
  have exactStore : initial = Goal.loaded g vs := (Calls.prepared prep).1
  subst initial
  let l : Lent.Loan := ⟨{c.live with stack := .block next :: spine, waited := false},c.saved,
    {m.live with store := store},m.saved,dst,m.input,m.room-1,looks.map (·.1),back,vs,c.ticks+1⟩
  refine .inl (.inr ⟨l,enough,?_,?_,?_,machine.start body,c.ticks+1,Goal.loaded g vs,rfl,rfl,?_,?_⟩)
  · simp [l,shared]
  · simp [l,target]
  · intro v r u value complete spans post sent shaped world n early
    have restored : m.room-1+1 = m.room := Nat.sub_add_cancel space
    change Calls.shape p ⟨{m.live with store := u},m.input,m.saved,m.room-1+1⟩ = true at shaped
    change I ⟨_,_,n⟩ ⟨{m.live with store := u},m.input,m.saved,m.room-1+1⟩ world
    rw [restored] at shaped ⊢
    have caller := Goal.actTyped (S := {m with live := {m.live with store := u}}) shaped
      (show p.fns[m.live.fid]? = some f by rw [atSlot,idx])
    exact resume u n world early (delivered v r u value complete spans post sent caller)
  · rw [machine.init]; exact reader.initial legal pre prep
  · rw [machine.init]; exact .start reader.test (Nat.le_refl _) prep

#print axioms enter
end Makoto.S1.HostLive.StaticFlow.Sequence.Reader
