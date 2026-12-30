import ValidatorBridgeReplaySelect

/-! Protection for an executable entry, including every finite
    running prefix. Both routes check the actual prepared store,
    including calls that use borrowed arguments. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
open Schema Raw Raw.Full Interprocedural HostLive
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

def Protected {S : Type} (eng : Engine S Full.Value Full.Fault)
    (p : Schema.Program) (f : Func) (b : Budget) (c : Config Window) (s : S) :=
  ∀ k z t, Full.Live machine eng p f b k c s z t →
    Full.valid eng p f s t ∧ k + Raw.rank b z ≤ Raw.rank b c ∧
    (∀ d, Full.effectAt machine eng p f t z.live.stack = .ok d → Full.Proposed eng s d) ∧
    (∀ e, Full.Fails machine eng p f b z t e → e = .limit ∨ Static.Named e)

def SafeAt (p : Schema.Program) (f : Func) (b : Budget)
    (c : Config Window) (s : Calls.State) : Scope → Prop
  | .ordinary => Protected Calls.engine p f b c s
  | .host _ => ∀ (obs : Machine.Obs) w rs,
      Protected (Machine.engine obs) p f b c ⟨s,w,rs⟩

variable {p : Schema.Program} {f : Func} {b : Budget} {fid : Nat} {scope : Scope}
    {args : List Full.Value} {c : Config Window} {store : Store}

theorem protect (ok : Interprocedural.Closed p scope) (inside : fid ∈ entries p scope)
    (begins : Calls.Begins p fid args b f c store) (input : Calls.Oracle) :
    SafeAt p f b c (Calls.boot f fid store b input) scope := by
  have prep := begins.2.2.2.2
  have boot := Calls.bootFirst (fid := fid) (b := b) (input := input) prep
  have distinct : (Calls.engine.books (Calls.boot f fid store b input)).Nodup :=
    boot.1.symm ▸ boot.2
  have shape : Calls.engine.shape p f (Calls.boot f fid store b input) = true := by
    rw [Calls.bootShape begins.2.1]
    exact (Calls.prepared prep).2.2.2.2.2
  cases scope with
  | ordinary =>
    intro k z t path
    obtain ⟨valid,rank,proposed⟩ := Full.preserved Calls.lawful path shape distinct
    refine ⟨valid,rank,proposed,?_⟩
    intro why failed
    rcases Calls.neverInvalid Ordinary.lawful ok begins Calls.noDuty path failed with
      ⟨limit,_⟩|known
    · exact .inl limit
    exact .inr (Static.named.mpr known)
  | host ids =>
    change StaticFlow.ClosedCalls p ids.contains at ok
    change fid ∈ ids at inside
    have pass := ok fid (List.contains_iff_mem.mpr inside) f begins.2.1
    have inv := StaticFlow.entered pass begins input
    intro obs w rs k z t path
    obtain ⟨valid,rank,proposed⟩ := Full.preserved (Machine.lawful obs) path shape distinct
    refine ⟨valid,rank,proposed,?_⟩
    intro why failed
    have reached := (StaticFlow.remains (StaticFlow.advances ok) inv path).1
    rcases StaticFlow.blames (StaticFlow.advances ok) reached failed with
      ⟨limit,_⟩|⟨known|⟨limit,_⟩,_⟩
    · exact .inl limit
    · exact .inr known
    exact .inl limit

theorem noInvalid {S : Type} {eng : Engine S Full.Value Full.Fault}
    {s t : S} {z : Config Window} {k : Nat} (safe : Protected eng p f b c s)
    (path : Full.Live machine eng p f b k c s z t) :
    ¬ Full.Fails machine eng p f b z t .invalid ∧
    ¬ Full.Fails machine eng p f b z t .trapped := by
  have h := (safe k z t path).2.2.2
  constructor
  · intro bad
    rcases h _ bad with impossible|named
    · contradiction
    exact named.1 rfl
  · intro bad
    rcases h _ bad with impossible|named
    · contradiction
    exact named.2.1 rfl

#print axioms protect
#print axioms noInvalid
end Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
