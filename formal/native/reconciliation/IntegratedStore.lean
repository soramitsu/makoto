import IntegratedStream

/-! A flat byte memory and allocation-tag model for the successful effect
    requests, with a fault injection point before each operation. -/
namespace NiuePay.IntegratedStore
open IntegratedCursor IntegratedStage IntegratedStream IntegratedMemory IntegratedStart
set_option autoImplicit false
set_option maxHeartbeats 8000000

structure Image where
  data : Addr → Byte
  tags : Addr → Tag

def put (m : Image) (a : Addr) (b : Nat) (v : Byte) : Image :=
  {m with data := fun x => if (x-a).toNat < b then v else m.data x}

def tagAt (m : Image) (a : Addr) (v : Tag) : Image :=
  {m with tags := fun x => if x = a then v else m.tags x}

structure World where
  mem : Image
  regs : Reg → Addr
  flags : BitVec 4
  scratch : Byte

def execute (w : World) : Request → World
  | .load a => {w with scratch := w.mem.data a}
  | .write a b val => {w with mem := put w.mem a b (val.getD w.scratch)}
  | .tag a v => {w with mem := tagAt w.mem a v}
  | .save r v => {w with regs := fun x => if x = r then v else w.regs x}
  | .flags v => {w with flags := v}

abbrev Test := Request → World → Bool

def drive (err : Test) : Driver World Request := fun a w =>
  if err a w then .raised a w else .returned (execute w a)

theorem returns (err : Test) : Returns (drive err) := by
  intro q s
  unfold drive
  split
  · exact .inr ⟨q,s,rfl⟩
  · exact .inl ⟨_,rfl⟩

theorem nominal (ops : List Request) (s : World) :
    perform (drive (fun _ _ => false)) ops s = .returned (ops.foldl execute s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons q qs ih => simp [perform,drive,resume,ih]

theorem successful (err : Test) (ops : List Request) (s t : World)
    (ok : perform (drive err) ops s = .returned t) : ops.foldl execute s = t := by
  induction ops generalizing s with
  | nil => exact Result.returned.inj ok
  | cons q qs ih =>
    by_cases h : err q s = true
    · simp [perform,drive,resume,h] at ok
    · simp [perform,drive,resume,h] at ok
      exact ih _ ok

theorem failed (err : Test) (ops : List Request) (s t : World) (q : Request) :
    perform (drive err) ops s = .raised q t ↔
    ∃ before rest : List Request, ops = before ++ q::rest ∧
      perform (drive err) before s = .returned t ∧ before.foldl execute s = t ∧
      err q t = true := by
  rw [fault]
  constructor
  · rintro ⟨before,r,rest,u,eq,ok,bad⟩
    by_cases h : err r u = true
    · simp [drive,h] at bad
      obtain ⟨rfl,rfl⟩ := bad
      exact ⟨before,rest,eq,ok,successful _ _ _ _ ok,h⟩
    · simp [drive,h] at bad
  · rintro ⟨before,rest,eq,ok,_,bad⟩
    exact ⟨before,q,rest,t,eq,ok,by simp [drive,bad]⟩

theorem copyWriteFault (err : Test) (s : World) (src dst : Addr)
    (rest : List Request) (ok : err (.load src) s = false)
    (bad : err (.write dst 1 none) (execute s (.load src)) = true) :
    perform (drive err) (.load src :: .write dst 1 none :: rest) s =
      .raised (.write dst 1 none) {s with scratch := s.mem.data src} := by
  simp [perform,drive,resume,ok,bad]
  rfl

theorem tagFault (err : Test) (s : World) (a : Addr) (v : Byte)
    (rest : List Request) (ok : err (.write a 16 (some v)) s = false)
    (bad : err (.tag a (addressTag a)) (execute s (.write a 16 (some v))) = true) :
    perform (drive err) (.write a 16 (some v) :: .tag a (addressTag a) :: rest) s =
      .raised (.tag a (addressTag a)) {s with mem := put s.mem a 16 v} := by
  simp [perform,drive,resume,ok,bad]
  rfl

theorem tag_bits (a : Addr) : addressTag a = a.extractLsb' 56 4 := by
  apply BitVec.eq_of_toNat_eq
  simp [addressTag,BitVec.toNat_ushiftRight]

def transfer (p : Plan) (c : Config) (s : Span) (n : Nat) (m : Image) :=
  let d := point p s n s.dst
  let src := point p s n s.src
  let byte := if copy p.kind then m.data src else c.data
  let data := put m d (stride p) byte
  if p.kind == .setg then tagAt data d (addressTag d) else data

def image (p : Plan) (c : Config) : Nat → Span → Image → Image
  | 0, _, m => m
  | n+1, s, m => image p c n (after p s) (transfer p c s n m)

theorem saved (p : Plan) (h : Head) (s : World) : ((save p h).foldl execute s).mem = s.mem := by
  unfold save
  split <;> rfl

theorem commits (p : Plan) (c : Config) (h : Head) (s : World) :
    ((update p c h).foldl execute s).mem = s.mem := by
  unfold update
  split
  · rfl
  split
  · rfl
  · exact saved _ _ _

theorem effects (p : Plan) (c : Config) (s : Span) (n : Nat) (m : World) :
    ((block p c s n).foldl execute m).mem = transfer p c s n m.mem := by
  cases k : p.kind <;> simp [block,transfer,k,copy,stride,execute]

theorem contents (p : Plan) (c : Config) (s : Span) (n : Nat) (m : World) :
    ((logical p c n s).1.foldl execute m).mem = image p c n s m.mem := by
  induction n generalizing s m with
  | zero =>
    simp only [logical,finish,image]
    split
    · rw [List.foldl_append]
      exact saved _ _ _
    · rfl
  | succ n ih =>
    simp only [logical,List.foldl_append,ih,image,commits,effects]

theorem result (p : Plan) (c : Config) (s : Span) (n fuel : Nat)
    (ok : Good p s n) (enough : n ≤ fuel) (err : Test) (m final : World)
    (completed : emitted p c (drive err) fuel (encode p s n) m = .returned final) :
    final.mem = image p c n s m.mem := by
  rw [streaming p c _ _ _ _ ok enough] at completed
  rw [← successful _ _ _ _ completed]
  exact contents p c s n m

#print axioms returns
#print axioms nominal
#print axioms successful
#print axioms failed
#print axioms copyWriteFault
#print axioms tagFault
#print axioms tag_bits
#print axioms contents
#print axioms result
end NiuePay.IntegratedStore
