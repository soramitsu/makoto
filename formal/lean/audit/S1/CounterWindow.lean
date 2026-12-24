import CounterTotal

/-! The recognized inner loop has no back edge. Prove that lowering
    it to a branch preserves every S1 flow, cut state and assertion,
    including faults and cuts inside a dispatch. -/
namespace Makoto.S1.Counter
set_option autoImplicit false
set_option maxHeartbeats 5000000

def round : Body :=
  .branch active (.branch positive (.seq call (.brk 0)) (.cont 1)) (.brk 0)

def conserved (s : State) := s.total+s.left = s.n
def original : Body := .loop conserved (measureOrder State.n) round

variable {p : Model} {s t : State} {x : Flow (Option Nat)} {g : Prop}

theorem escaped (r : Run p call s t x g) (ne : x ≠ .next) :
    back x = false ∧ unwind x = x := by
  cases r with
  | cut => exact ⟨rfl,rfl⟩
  | call => contradiction
  | propagate child stop =>
    rename_i flow
    cases flow <;> exact ⟨rfl,rfl⟩

theorem once (r : Run p round s t x g) :
    back x = false ∧ Run p single s t (unwind x) g := by
  cases r with
  | cut => exact ⟨rfl,.cut⟩
  | no inactive skipped =>
    cases skipped with
    | cut => exact ⟨rfl,.no inactive .cut⟩
    | brk => exact ⟨rfl,.no inactive .skip⟩
  | yes active arm =>
    cases arm with
    | cut => exact ⟨rfl,.yes active .cut⟩
    | no out jump =>
      cases jump with
      | cut => exact ⟨rfl,.yes active (.no out .cut)⟩
      | cont => exact ⟨rfl,.yes active (.no out .cont)⟩
    | yes pos invoked =>
      cases invoked with
      | cut => exact ⟨rfl,.yes active (.yes pos .cut)⟩
      | seq sent stop =>
        cases stop with
        | cut => exact ⟨rfl,.yes active (.yes pos (.seq sent .cut))⟩
        | brk => exact ⟨rfl,.yes active (.yes pos (.seq sent .skip))⟩
      | stop sent ne =>
        obtain ⟨done,same⟩ := escaped sent ne
        rw [same]
        exact ⟨done,.yes active (.yes pos (.stop sent ne))⟩

theorem restore (r : Run p single s t x g) :
    ∃ y, Run p round s t y g ∧ back y = false ∧ unwind y = x := by
  cases r with
  | cut => exact ⟨_,.cut,rfl,rfl⟩
  | no inactive skipped =>
    cases skipped with
    | cut => exact ⟨_,.no inactive .cut,rfl,rfl⟩
    | skip => exact ⟨_,.no inactive .brk,rfl,rfl⟩
  | yes active arm =>
    cases arm with
    | cut => exact ⟨_,.yes active .cut,rfl,rfl⟩
    | no out jump =>
      cases jump with
      | cut => exact ⟨_,.yes active (.no out .cut),rfl,rfl⟩
      | cont => exact ⟨_,.yes active (.no out .cont),rfl,rfl⟩
    | yes pos invoked =>
      cases invoked with
      | cut => exact ⟨_,.yes active (.yes pos .cut),rfl,rfl⟩
      | seq sent stop =>
        cases stop with
        | cut => exact ⟨_,.yes active (.yes pos (.seq sent .cut)),rfl,rfl⟩
        | skip => exact ⟨_,.yes active (.yes pos (.seq sent .brk)),rfl,rfl⟩
      | stop sent ne =>
        obtain ⟨done,same⟩ := escaped sent ne
        exact ⟨_,.yes active (.yes pos (.stop sent ne)),done,same⟩

theorem unroll (ok : conserved s) (r : Run p original s t x g) :
    ∃ f, Run p single s t x f ∧ (g ↔ f) := by
  cases r with
  | cut => exact ⟨_,.cut,Iff.rfl⟩
  | repeatRound first backEdge _ =>
    rw [(once first).1] at backEdge
    contradiction
  | leave first _ => exact ⟨_,(once first).2,by simp [ok]⟩

theorem roll (ok : conserved s) (r : Run p single s t x g) :
    ∃ f, Run p original s t x f ∧ (g ↔ f) := by
  obtain ⟨y,seen,done,rfl⟩ := restore r
  exact ⟨_,.leave seen done,by simp [ok]⟩

#print axioms unroll
#print axioms roll
end Makoto.S1.Counter
