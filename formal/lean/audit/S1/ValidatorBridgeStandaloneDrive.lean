import ValidatorBridgeStandaloneBytes

/-! Every attempt from an admitted external call either returns with a
    typed final state and a conserved result ledger, or identifies the
    precise reached instruction and owner inventory at a permitted stop. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
open Schema Raw Raw.Full Interprocedural HostLive
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {S : Type} {eng : Engine S Full.Value Full.Fault} {p : Schema.Program} {f : Func}
    {b : Budget} {c : Config Window} {s : S}

def Explains (eng : Engine S Full.Value Full.Fault)
    (p : Schema.Program) (f : Func) (b : Budget) (c : Config Window) (s : S) (n : Nat) :
    Outcome Window S Full.Value Full.Fault → Prop
  | .success out => Full.Correct machine eng p f b c s out
  | .rejected why i ticks => (why = .limit ∨ Static.Named why) ∧
      ∃ k z t, k ≤ n ∧ Full.Live machine eng p f b k c s z t ∧
        Full.Stops machine eng p f b (n-k) z t why i ticks ∧ Full.valid eng p f s t ∧
        k + Raw.rank b z ≤ Raw.rank b c ∧
        ∀ d, Full.effectAt machine eng p f t z.live.stack = .ok d → Full.Proposed eng s d

theorem result (law : Full.Lawful eng) (limit : eng.limit = .limit)
    (safe : Protected eng p f b c s) (n : Nat) :
    Explains eng p f b c s n (drive machine eng p f b n c s) := by
  cases h : drive machine eng p f b n c s with
  | success out =>
    have initial := (safe 0 c s (.here c s)).1
    exact Full.correct law initial.2.2.1 h
  | rejected why i ticks =>
    obtain ⟨k,z,t,bound,path,stop⟩ := Full.locateFailure h
    obtain ⟨valid,rank,proposed,allowed⟩ := safe k z t path
    refine ⟨?_,k,z,t,bound,path,stop,valid,rank,proposed⟩
    rcases stop.2 with ⟨_,cap,_⟩|⟨_,_,fails⟩
    · exact .inl (cap.trans limit)
    exact allowed why fails

def Runs (p : Schema.Program) (f : Func) (b : Budget) (c : Config Window)
    (s : Calls.State) : Scope → Prop
  | .ordinary => ∀ n, Explains Calls.engine p f b c s n (drive machine Calls.engine p f b n c s)
  | .host _ => ∀ (obs : Machine.Obs) w rs n, Explains (Machine.engine obs) p f b c ⟨s,w,rs⟩ n
      (drive machine (Machine.engine obs) p f b n c ⟨s,w,rs⟩)

theorem outcomes {scope : Scope} {t : Calls.State} (safe : SafeAt p f b c t scope) :
    Runs p f b c t scope := by
  cases scope with
  | ordinary => exact result Calls.lawful rfl safe
  | host ids => exact fun obs w rs => result (Machine.lawful obs) rfl (safe obs w rs)

theorem attempts {bytes : List UInt8} {fuel i : Nat} {whole : Bool} {a : Audit}
    {args : List Full.Value} {x : Start} (ok : inspect bytes fuel whole = some a)
    (start : a.beginAt i args b = some x) :
    (args.flatMap Full.Value.owners).Nodup ∧ typed a.program x.fn x.store = true ∧
    ∀ input, Runs a.program x.fn b x.control (Calls.boot x.fn i x.store b input) a.scope := by
  obtain ⟨_,_,begins,safe⟩ := through ok start
  obtain ⟨_,_,_,_,distinct,typed⟩ := Calls.prepared begins.2.2.2.2
  exact ⟨distinct,typed,fun input => outcomes (safe input)⟩

#print axioms result
#print axioms outcomes
#print axioms attempts
end Makoto.S1.ValidatorBridge.Flow.Joins.Standalone
