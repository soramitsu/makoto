import SpillMemory

/-!
Project exactly the SP-relative effects of one executed instruction.
Both words of a pair are observed independently. A load succeeds only
if the little-endian byte read agrees with its tagged source. The
caller supplies the argument at offset 144 above the private frame.
-/
namespace NiuePay.A64.Deferred.Spill
open NiuePay.Batch
open Bytes (Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def usesSP : Op → Bool
  | .subSp _ | .addSp _ => true
  | .ldr _ b _ | .str _ b _ | .ldp _ _ b _ | .stp _ _ b _ | .indexed _ _ b _ => b == 31
  | _ => false

/-- The six paired saves, four paired spills, seventeen single loads
and six paired restores, bracketed by SP adjustment. -/
theorem sites : llvm.filter usesSP =
    [.subSp 144,
     .stp 28 27 31 48, .stp 26 25 31 64, .stp 24 23 31 80,
     .stp 22 21 31 96, .stp 20 19 31 112, .stp 29 30 31 128,
     .ldr 10 31 144, .stp 8 9 31 16, .stp 15 11 31 32, .stp 26 27 31 0,
     .ldr 16 31 24, .ldr 16 31 16, .ldr 12 31 32, .ldr 12 31 40,
     .stp 16 7 31 32, .ldr 16 31 24, .ldr 16 31 16,
     .ldr 15 31 0, .ldr 11 31 32, .ldr 15 31 8, .ldr 11 31 40,
     .ldr 11 31 32, .ldr 11 31 40, .ldr 2 31 0, .ldr 15 31 32,
     .ldr 16 31 8, .ldr 11 31 40,
     .ldp 29 30 31 128, .ldp 20 19 31 112, .ldp 22 21 31 96,
     .ldp 24 23 31 80, .ldp 26 25 31 64, .ldp 28 27 31 48, .addSp 144] := by rfl

private def source (s : CPU) (r : Nat) := if r == 31 then Value.small 0 else s.x r

def access (e : Env) (n : Lengths) (m : Memory) (cpu : CPU) (unknown : Nat → Word) :
    Op → Option Memory
  | .stp a b base k =>
    if base == 31 then
      let mid := write e n m k (source cpu a) (unknown a)
      some (write e n mid (k+8) (source cpu b) (unknown b))
    else some m
  | .str a base k =>
    if base == 31 then some (write e n m k (source cpu a) (unknown a)) else some m
  | .ldr _ base k =>
    if base == 31 then
      if check e n m cpu k then some m else none
    else some m
  | .ldp _ _ base k =>
    if base == 31 then
      if check e n m cpu k && check e n m cpu (k+8) then some m else none
    else some m
  | _ => some m

variable {e : Env} {n : Lengths} {m : Memory} {cpu next : CPU} {op : Op}
    {row : Option Row} {pc k : Nat} {v : Value}

-- Specializations of the CPU's register and memory functions. The
-- changes of type in the proofs below use definitional equality.
private def put (s : CPU) (r : Nat) (x : Value) :=
  {s with x := fun j => if j == r then x else s.x j}

private def load (s : CPU) (off : Nat) : Option Value := do
  guard (off % 8 == 0)
  guard s.frame
  if off == 144 then return .desc 7
  guard (off < 144)
  match s.stack off with
  | .unknown => none
  | x => return x

private def store (s : CPU) (off : Nat) (x : Value) : Option CPU := do
  guard (off % 8 == 0)
  guard (s.frame && off < 144)
  return {s with stack := fun j => if j == off then x else s.stack j}

private def dst (s : CPU) (off : Nat) (x : Value) : Option CPU := do
  guard (off % 8 == 0)
  let .totals := s.x 0 | none
  guard (off < 96)
  return {s with dst := fun j => if j == off then x else s.dst j, dirty := true}

private theorem read (view : Bytes.View m e.call e.slice) (rep : Holds e n m cpu)
    (ok : load cpu k = some v) : check e n m cpu k = true := by
  by_cases a : k % 8 = 0
  · apply checked view rep a
    by_cases arg : k = 144
    · exact Or.inl arg
    by_cases h : k < 144
    · exact Or.inr ⟨h, fun bad => by simp [load, arg, bad] at ok⟩
    · simp [load, guard, failure, arg, h] at ok
  · simp [load, guard, failure, a] at ok

private theorem wrote (view : Bytes.View m e.call e.slice) (rep : Holds e n m cpu)
    (ok : store cpu k v = some next) (u : Word) :
    Holds e n (write e n m k v u) next ∧ Outside e m (write e n m k v u) := by
  by_cases a : k % 8 = 0
  · by_cases h : k < 144
    · simp only [store, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
      obtain ⟨_,_,_,_,rfl⟩ := ok
      exact stored view rep a h v u
    · simp [store, guard, failure, h] at ok
  · simp [store, guard, failure, a] at ok

private theorem dstStack (ok : dst cpu k v = some next) : next.stack = cpu.stack := by
  cases h : cpu.x 0 <;> simp [dst, h] at ok
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at ok
  obtain ⟨_,_,_,_,rfl⟩ := ok
  rfl

private def bases : Op → Bool
  | .str _ b _ | .stp _ _ b _ => b == 0 || b == 31
  | .indexed _ _ b _ => b != 31
  | _ => true

private theorem base (site : code pc = some op) : bases op = true := by
  rw [codeEq] at site
  have all : llvm.all bases = true := by rfl
  exact List.all_eq_true.mp all op (List.mem_of_getElem? site)

private theorem unchanged (site : code pc = some op) (skip : usesSP op = false)
    (ok : transfer n row cpu op = some next) : next.stack = cpu.stack := by
  have bp := base site
  cases op
  case str a b d =>
    simp [bases] at bp
    rcases bp with rfl|rfl
    · change dst cpu d (source cpu a) = _ at ok
      exact dstStack ok
    · contradiction
  case stp a b c d =>
    simp [bases] at bp
    rcases bp with rfl|rfl
    · change (dst cpu d (source cpu a)).bind
        (fun mid => dst mid (d+8) (source cpu b)) = _ at ok
      obtain ⟨_, first, second⟩ := Option.bind_eq_some_iff.mp ok
      exact (dstStack second).trans (dstStack first)
    · contradiction
  case' tst r mask => rcases mask with _|_|mask
  case' cset _ c => cases c
  case' cinc _ _ c => cases c
  case' csinc _ _ _ c => cases c
  case' csel _ _ _ c => cases c
  all_goals try contradiction
  all_goals
    simp only [transfer] at ok
    repeat' (split at ok <;> try contradiction)
    all_goals try contradiction
    all_goals
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
      repeat' (rcases ok with ⟨_,_,ok⟩)
      rfl

theorem instruction (view : Bytes.View m e.call e.slice) (rep : Holds e n m cpu)
    (site : code pc = some op) (ok : transfer n row cpu op = some next) (unknown : Nat → Word) :
    ∃ now, access e n m cpu unknown op = some now ∧ Holds e n now next ∧ Outside e m now := by
  cases active : usesSP op with
  | false =>
    have eq := unchanged site active ok
    refine ⟨m, ?_, ?_, Outside.refl e m⟩
    · cases op <;> try rfl
      all_goals simp only [usesSP] at active
      all_goals simp [access, active]
    · unfold Holds
      rw [eq]
      exact rep
  | true =>
    have bp := base site
    cases op <;> try contradiction
    case subSp =>
      simp only [transfer, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
      obtain ⟨_,_,rfl⟩ := ok
      exact ⟨m, rfl, rep, Outside.refl e m⟩
    case addSp =>
      simp only [transfer, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
      obtain ⟨_,_,rfl⟩ := ok
      exact ⟨m, rfl, rep, Outside.refl e m⟩
    case str a b k =>
      simp [usesSP] at active
      subst b
      change store cpu k (source cpu a) = _ at ok
      exact ⟨_, rfl, wrote view rep ok (unknown a)⟩
    case stp a b c k =>
      simp [usesSP] at active
      subst c
      change (store cpu k (source cpu a)).bind
        (fun mid => store mid (k+8) (source cpu b)) = _ at ok
      obtain ⟨_, first, second⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨step, start⟩ := wrote view rep first (unknown a)
      obtain ⟨last, finish⟩ := wrote (start.view view) step second (unknown b)
      exact ⟨_, rfl, last, start.trans finish⟩
    case ldr d b k =>
      simp [usesSP] at active
      subst b
      change (load cpu k).bind (fun w => some (put cpu d w)) = _ at ok
      obtain ⟨w, found, after⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj after
      exact ⟨m, by simp [access, read view rep found], rep, Outside.refl e m⟩
    case ldp a b c k =>
      simp [usesSP] at active
      subst c
      change (load cpu k).bind (fun x => (load cpu (k+8)).bind
        (fun y => some (put (put cpu a x) b y))) = _ at ok
      obtain ⟨x, first, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨y, second, after⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj after
      exact ⟨m, by simp [access, read view rep first, read view rep second], rep, Outside.refl e m⟩
    case indexed =>
      simp [bases] at bp
      simp [usesSP, bp] at active

#print axioms sites
#print axioms instruction
end NiuePay.A64.Deferred.Spill
