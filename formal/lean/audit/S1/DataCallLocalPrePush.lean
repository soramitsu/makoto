import DataCallLocalPreBytes
import DataCallCapacityPath
import DataCallCapacityWire

/-! Use the actual branch on len < capacity. The program reads the two
    quantities into temporaries 2 and 3. At the guarded push they give
    the vector's current dimensions for every input. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Generic Generic.Capacity
open Exchange (wordTy dst)
namespace Guarded

def len : Term := .var (.free 0 wordTy)
def cap : Term := .var (.free 1 wordTy)
def claim : Term := .bin .lt len cap
def branch : Term := .bin .eq (.test false claim) .yes
def call : Site :=
  { caller := 2, site := 4, target := 1, args := args,
    sym := {
      cur := [none,none,some len,some cap], facts := [branch],
      binders := [⟨0,wordTy,.version 2 0⟩,⟨1,wordTy,.reply 1⟩] },
    rows := [], vector := ⟨len,cap⟩, required := [claim] }

variable [Meaning]

theorem valid : Valid call p := by
  refine ⟨⟨Capacity.entry,rfl,rfl,by simp [call]⟩,Capacity.entry,push,rfl,rfl,?_⟩
  intro op tag _
  change some HeapOp.VecPush = some op at tag
  cases tag
  refine ⟨⟨_,_,_,pushRecord,rfl,rfl⟩,rfl,?_⟩
  intro r mem ρ _ facts
  have proof := facts branch (List.mem_singleton_self _)
  rw [show r = claim from List.mem_singleton.mp mem]
  exact judgedYes.mp proof

def valuation (a : Capacity.Input) : Valuation
  | .free 0 _ => .int a.xs.length
  | .free 1 _ => .int a.cap
  | _ => .unit

theorem describes (a : Capacity.Input) (yes : a.room = true) :
    Describes call p Capacity.entry push a.guarded := by
  have lt : a.xs.length < a.cap := of_decide_eq_true yes
  refine ⟨valuation a,?_,?_,?_,?_⟩
  · rintro (_|_|_|_|k) t found
    · contradiction
    · contradiction
    · cases found
      refine ⟨_,_,rfl,rfl,.int (fun _ => inputSize (Nat.lt_trans lt a.small)),.node rfl rfl ?_⟩
      rintro (_|k) <;> simp
    · cases found
      refine ⟨_,_,rfl,rfl,.int (fun _ => inputSize a.small),.node rfl rfl ?_⟩
      rintro (_|k) <;> simp
    · simp [call] at found
  · intro v mem
    simp only [call,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> exact .int (fun h => nomatch h)
  · intro h mem
    rw [show h = branch from List.mem_singleton.mp mem]
    apply judgedYes.mpr
    change (a.xs.length : Int) < a.cap
    omega
  · intro op tag _ _ q rest id capacity xs seen read
    change some HeapOp.VecPush = some op at tag
    cases tag
    cases seen
    rw [vector a a.guarded rfl] at read
    cases read
    exact ⟨by rw [List.length_map]; rfl,fun _ => rfl⟩

theorem locate (a : Capacity.Input) (b : Budget) {c : Config Window} {s : State} (pc : At a b c s) :
    Located [call] p c s := by
  intro w k x next dst' i xs ghosts f g top found kind fn target duty
  cases pc <;> cases top <;> cases found <;> cases kind <;> cases fn <;> cases target
  · rcases duty with no | ⟨op,tag,need⟩
    · exact (no rfl).elim
    · change some HeapOp.VecCapacity = some op at tag
      cases tag; contradiction
  · exact ⟨call,by simp,rfl,rfl,rfl,rfl,describes a (by assumption)⟩

omit [Meaning] in
theorem certified (a : Capacity.Input) (b : Budget) (n : Nat) :
    (∀ q, Represents wire q ↔ q = p) ∧
    ((∃ out, entryAt 256 wire 2 a.values b n = .success out ∧
      Ensures p 2 a.values b n out ∧ Lengths p Capacity.entry a.values out) ∨
    ∃ why i ticks, entryAt 256 wire 2 a.values b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  refine Pre.fromBytes (sites := [call]) (code := body) decoded Capacity.accepted rfl rfl a.admissible ?_ ?_
  · intro u mem
    cases List.mem_singleton.mp mem
    exact valid
  intro c m begins
  have pc := begins.2.2.1
  have start := begins.2.2.2.2
  have init : beginAt machine p 2 = some (cfg 0) := rfl
  rw [init] at pc
  rw [a.prepared] at start
  cases pc
  cases start
  exact ⟨At a b,.initial,locate a b,preserve a b⟩

/-- Removing a required row or the guarding fact fails for distinct reasons:
    regeneration catches the former, and the all-zero valuation the latter. -/
theorem missing : ¬ Valid {call with required := []} p := by
  rintro ⟨_,f,g,src,dst,ok⟩
  cases src; cases dst
  have made := (ok .VecPush rfl rfl).2.1
  contradiction

theorem unguarded : ¬ Valid {call with sym := {call.sym with facts := []}} p := by
  rintro ⟨_,f,g,src,dst,ok⟩
  cases src; cases dst
  have fail := (ok .VecPush rfl rfl).2.2 claim (List.mem_singleton_self _)
    (fun _ => .int 0) (by
      intro v mem
      simp only [call,Sym.raise,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl <;> exact .int (fun h => nomatch h)) (by simp [Sym.raise])
  exact (Int.lt_irrefl 0) fail

theorem full (a : Capacity.Input) (eq : a.xs.length = a.cap) :
    ¬ Describes call p Capacity.entry push a.guarded := by
  rintro ⟨ρ,_,_,facts,agree⟩
  obtain ⟨size,space⟩ := agree .VecPush rfl rfl (by decide) dst [.Value (.Copy 1)]
    a.id a.cap (a.xs.map octet) rfl (vector a a.guarded rfl)
  have lt : claim.holds p ρ := judgedYes.mp (facts branch (List.mem_singleton_self _))
  change len.val p ρ = _ at size
  have bound : cap.val p ρ = _ := space (by decide)
  simp only [claim,Term.holdsLt,size,bound,List.length_map,eq] at lt
  exact Int.lt_irrefl _ lt

#print axioms valid
#print axioms missing
#print axioms unguarded
#print axioms full
#print axioms describes
#print axioms locate
#print axioms certified
end Guarded
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre
