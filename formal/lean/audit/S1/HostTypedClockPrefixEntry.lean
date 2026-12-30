import HostTypedClockPrefixLast

/-! Exact classification at the public allocating entry. A zero depth
    fails before initialization. Every other limit is reconstructed by
    the live trace, including every possible shorter live prefix. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
open Schema HostLive Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {o : HostBox.Oracle} {p : Schema.Program} {f : Func}
    {b : Raw.Budget} {q z : Raw.Config Raw.Window} {s u : HostBox.Memory obs}
    {d : HostBox.Change obs} {k : StmtKind} {n site ticks : Nat}

variable {xs : List Turn} {a : HostBox.Request obs}

theorem Trail.maximal {fuel : Nat} {y : Raw.Config Raw.Window} {m : HostBox.Memory obs}
    (path : Trail Raw.machine (HostReserve.engine obs o) HostBox.Memory.host p f b q s xs z u)
    (why : Cause p f b o (fuel-xs.length) z u site ticks)
    (live : Live Raw.machine (HostReserve.engine obs o) p f b n q s y m) (room : n ≤ fuel) :
    n ≤ xs.length ∧
    Trail Raw.machine (HostReserve.engine obs o) HostBox.Memory.host p f b q s (xs.take n) y m := by
  induction path generalizing n fuel with
  | here =>
    cases live with
    | here => exact ⟨Nat.le_refl _,.here ..⟩
    | more go _ =>
      simp only [List.length_nil,Nat.sub_zero] at why
      rcases why.2 with ⟨zero,_⟩|⟨_,_,_,reason⟩
      · omega
      rcases reason with ⟨spent,_⟩|⟨_,bad,_⟩
      · rw [unspent (.inl go.2.2.1)] at spent; contradiction
      · rw [go.1] at bad; contradiction
  | @next q z s u xs d first rest ih =>
    cases live with
    | here => exact ⟨Nat.zero_le _,.here ..⟩
    | @more k _ _ _ _ e go later =>
      have same := go.1
      rw [first.1] at same
      cases same
      have sub : fuel-xs.length.succ = fuel-1-xs.length := by omega
      rw [List.length_cons,sub] at why
      obtain ⟨short,path⟩ := ih why later (by omega)
      exact ⟨Nat.succ_le_succ short,.next first path⟩

def Covered (p : Schema.Program) (a : HostBox.Request obs) (f : Func)
    (q : Raw.Config Raw.Window) (s : HostBox.Memory obs) (xs : List Turn) : Prop :=
  let eng := HostReserve.engine obs a.oracle
  ∀ k y m, Live Raw.machine eng p f a.budget k q s y m → k ≤ a.fuel →
    k ≤ xs.length ∧
    Trail Raw.machine eng HostBox.Memory.host p f a.budget q s (xs.take k) y m ∧
    AllCuts Raw.machine eng HostBox.Memory.host p f a.budget q s (xs.take k) y m

def AtLimit (p : Schema.Program) (a : HostBox.Request obs) (site ticks : Nat) : Prop :=
  (a.budget.depth = 0 ∧ site = 0 ∧ ticks = 0) ∨
  ∃ f q store xs z u, 0 < a.budget.depth ∧ p.fns[a.fid]? = some f ∧
    Raw.beginAt Raw.machine p a.fid = some q ∧ Calls.prepare p f a.args = some store ∧
    let s := HostBox.start a f store
    let eng := HostReserve.engine obs a.oracle
    xs.length ≤ a.fuel ∧ Trail Raw.machine eng HostBox.Memory.host p f a.budget q s xs z u ∧
    AllCuts Raw.machine eng HostBox.Memory.host p f a.budget q s xs z u ∧
    Covered p a f q s xs ∧ Accounted p a f q store ∧
    Stops Raw.machine eng p f a.budget (a.fuel-xs.length) z u .limit site ticks ∧
    Stops Raw.source eng p f a.budget (a.fuel-xs.length) (Raw.erase Raw.machine z) u
      .limit site ticks ∧
    Cause p f a.budget a.oracle (a.fuel-xs.length) z u site ticks ∧
    Last p a f q s xs z ticks

theorem limitIff : HostReserve.enter p a = .rejected .limit site ticks ↔ AtLimit p a site ticks := by
  constructor
  · intro no
    unfold HostReserve.enter at no
    split at no
    · rename_i zero
      cases no
      exact .inl ⟨zero,rfl,rfl⟩
    rename_i depth
    have deep := Nat.pos_of_ne_zero depth
    split at no
    · rename_i f q index init
      split at no
      · rename_i store prep
        obtain ⟨k,z,u,room,path,stop⟩ := locateFailure no
        obtain ⟨xs,rfl,trail,cuts⟩ := prefixes (allocating obs a.oracle) path
        have safety := accounted deep index init prep
        have sync := (safety _ _ _ path).1
        have stock : 0 < a.fuel - xs.length → 0 < u.stock.length :=
          fun _ => HostReserve.remaining path (by omega)
        have why := (causeIff sync stock).mp stop
        refine .inr ⟨f,q,store,xs,z,u,deep,index,init,prep,room,trail,cuts,?_,safety,stop,
          stopSource stop,why,last init trail why⟩
        intro k y m live enough
        obtain ⟨le,left⟩ := trail.maximal why live enough
        exact ⟨le,left,left.cuts (allocating obs a.oracle)⟩
      · cases no
    · cases no
  · rintro (⟨zero,rfl,rfl⟩|⟨f,q,store,xs,z,u,deep,index,init,prep,room,path,_,_,_,_,_,why,_⟩)
    · simp [HostReserve.enter,zero]
    · simp only [HostReserve.enter,Nat.ne_of_gt deep,if_false,index,init,prep]
      exact refused path.live room why

theorem entryIff {bs : List UInt8} :
    HostReserve.entry bs a = .rejected .limit site ticks ↔
      ∃ p, Raw.decodeAll bs = some p ∧ AtLimit p a site ticks := by
  cases dec : Raw.decodeAll bs with
  | none => simp [HostReserve.entry,dec]
  | some p => simp [HostReserve.entry,dec,limitIff]

#print axioms Trail.maximal
#print axioms limitIff
#print axioms entryIff
end Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
