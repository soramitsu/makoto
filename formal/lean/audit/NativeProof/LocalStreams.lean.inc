import LocalArenaGroups
import LocalOwnerWire
import LocalSearchRead
import PlainReplay
import PlainOrigin

/-!
Recover the two remaining process streams with the same allocation
history and search frames. The model supplies the exact owner lines.
The observed base is present only for the reusable slab.
-/
namespace NativeProof.LocalStreams
open LocalWire (Rows bytes fields)
open LocalSearchWire (infer search)
open LocalArenaGroups (Samples)
open PlainDecision (recorded result casesBefore)

def readArena := LocalArenaGroups.read LocalOwnerWire.calls LocalOwnerWire.cleanup

def logItems (base : Option Nat) :=
  LocalArenaGroups.file base LocalOwnerWire.calls LocalOwnerWire.cleanup

def slab (calls : ArenaTrace.Groups) : Option Nat → Bool
  | none => true
  | some p =>
    match calls with
    | (.grant b :: _) :: _ => decide (p = b.base ∧ 384 ≤ p ∧ p % 8 = 0 ∧ p + 30720 ≤ 2^64)
    | _ => false

def allocation (ns : List Nat) (base : Option Nat) (calls : ArenaTrace.Groups)
    (stop : List Arena.Event) (samples : Samples) : Bool :=
  decide (calls.length = 35 ∧ samples.length = 35 ∧
    (calls.flatten ++ stop).length = 100 ∧ samples.flatten.length = 306) &&
  slab calls base && LocalArenaWire.check ns (logItems base calls stop samples)

def searches (ns : List Nat) (fs : List PlainTrace.Frame) (answers : List (Option Nat)) :=
  LocalWireLookup.check ns (fun _ => true) (search fs answers)

variable {ns ms : List Nat} {base : Option Nat} {calls : ArenaTrace.Groups}
  {stop : List Arena.Event} {samples : Samples} {fs : List PlainTrace.Frame}
  {answers : List (Option Nat)}

theorem searchBytes (ok : searches ms fs answers = true) :
    ∃ rs, search fs answers = some rs ∧ rs.length = 388 ∧
      ∀ raw, LocalSearchRead.rows raw = some rs ↔ raw = bytes ms := by
  obtain ⟨rs, h, _, seen⟩ := LocalWireReader.recover ok
  refine ⟨rs, h, LocalSearchWire.count h, ?_⟩
  obtain ⟨_, eq, good⟩ := LocalWireReader.decode_iff.mp seen
  intro raw
  constructor
  · intro parsed
    obtain ⟨ls, got, typed⟩ := Option.bind_eq_some_iff.mp parsed
    have decoded : LocalWireReader.decode (ls.map infer) raw = some rs := by
      rwa [LocalWireReader.decode, got, Option.bind_some]
    exact (LocalWireReader.decode_iff.mp decoded).2.1.trans eq.symm
  · intro same
    have shape : (fields rs).map infer = LocalWireReader.schema rs := by
      rw [fields, List.map_map, LocalWireReader.schema]
      exact List.map_congr_left (LocalSearchWire.shape h)
    have got := LocalFrame.read_iff.mpr ⟨eq, LocalWire.framed good⟩
    rw [same, LocalSearchRead.rows, got, Option.bind_some, shape]
    rwa [LocalWireReader.decode, got, Option.bind_some] at seen

theorem arenaBytes (ok : allocation ns base calls stop samples = true) :
    (∀ raw, readArena raw = some (base, calls, stop, samples) ↔ raw = bytes ns) ∧
    ∀ raw, LocalArenaWire.read raw = some (logItems base calls stop samples) ↔ raw = bytes ns := by
  simp only [allocation, Bool.and_eq_true, decide_eq_true_eq] at ok
  have a := ok.1.1.1.trans LocalOwnerWire.count.symm
  have b := ok.1.1.2.1.trans LocalOwnerWire.count.symm
  exact ⟨LocalArenaGroups.unique a b ok.2, LocalArenaWire.recover ok.2⟩

theorem reconstructed (ok : searches ms fs answers = true) (raw : List Nat) :
    LocalSearchRead.read raw = some (fs, answers) ↔ raw = bytes ms := by
  obtain ⟨rs, h, _, seen⟩ := searchBytes ok
  have recovered := LocalSearchRead.recover h ((seen _).mpr rfl)
  constructor
  · intro other
    exact (LocalSearchRead.unique h other).trans (LocalSearchRead.unique h recovered).symm
  · rintro rfl
    exact recovered

structure Verified (ns ms : List Nat) (base : Option Nat) (calls : ArenaTrace.Groups)
    (stop : List Arena.Event) (samples : Samples) (fs : List PlainTrace.Frame)
    (answers : List (Option Nat)) : Prop where
  allocationBytes : ∀ raw, LocalArenaWire.read raw = some (logItems base calls stop samples) ↔
    raw = bytes ns
  groups : ∀ raw, readArena raw = some (base, calls, stop, samples) ↔ raw = bytes ns
  placement : slab calls base = true
  counts : calls.length = 35 ∧ samples.length = 35 ∧
    (calls.flatten ++ stop).length = 100 ∧ samples.flatten.length = 306
  searchLog : ∃ rs, search fs answers = some rs ∧ rs.length = 388 ∧
    ∀ raw, LocalSearchRead.rows raw = some rs ↔ raw = bytes ms
  frames : ∀ raw, LocalSearchRead.read raw = some (fs, answers) ↔ raw = bytes ms
  decisions : (fs.map recorded).map result = answers.map some ∧
    (fs.map recorded).map result = casesBefore.map (fun x => SearchC.locate x.1 x.2)
  execution : PlainReplay.Verified calls stop fs
  descriptors : ArenaFields.check Arena.empty calls ArenaFields.expected samples = true
  continuity : PlainOrigin.Continuous samples fs

theorem verify (a : allocation ns base calls stop samples = true)
    (s : searches ms fs answers = true) (ran : PlainReplay.Verified calls stop fs)
    (desc : ArenaFields.check Arena.empty calls ArenaFields.expected samples = true)
    (same : PlainOrigin.Continuous samples fs) :
    Verified ns ms base calls stop samples fs answers := by
  obtain ⟨groups, canonical⟩ := arenaBytes a
  obtain ⟨rs, plan, count, unique⟩ := searchBytes s
  simp only [allocation, Bool.and_eq_true, decide_eq_true_eq] at a
  exact ⟨canonical, groups, a.1.2, a.1.1, ⟨rs, plan, count, unique⟩,
    reconstructed s, LocalSearchWire.decisions plan, ran, desc, same⟩

run_cmd do
  checkNativeProofAxioms ``searchBytes
  checkNativeProofAxioms ``arenaBytes
  checkNativeProofAxioms ``reconstructed
  checkNativeProofAxioms ``verify

end NativeProof.LocalStreams
