import HostLoanPartitionScan

/-! The endpoint map describes the actual pre-call store on every
    continuing path of the ordinary call machine, at any stack depth.
    The static location checker remains responsible for path shape,
    mutation modes, ticket freshness and the order of lending. -/
namespace Makoto.S1.Raw.Full.Calls.Partition
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {p : Program} {f : Func} {b : Budget} {c z : Config Window} {s t : State}
    {d : Change} {src : Sources} {v : Values} {n fid : Nat} {k : Spine Window}
    {args : List Value} {next : Window} {x : Stmt} {m : Store} {input : Oracle}

theorem paid (all : All p) (code : Code src (x::machine.rest next))
    (tracked : Tracks src v s.live.store) (tail : Stack k)
    (saved : Saved c) (ok : perform p s x.kind = .ok d) :
    InvAt (act machine b
      {c with live := {c.live with stack := .block next :: k, waited := false}, ticks := c.ticks+1}
      (plan p d.advice x)).state d.data := by
  obtain ⟨_,below,later⟩ := head code
  cases transfer : carry src x.kind with
  | none =>
    rw [transfer] at later
    exact acting (cons.mpr ⟨later,tail⟩) saved (planned all below)
  | some dst =>
    rw [transfer] at later
    obtain ⟨proceed,nextMap⟩ := carried tracked transfer ok
    rw [proceed]
    exact ⟨⟨dst,v,later,nextMap,tail⟩,saved⟩

theorem advance (all : All p) (prior : InvAt c s) (go : Go machine engine p f b c s d) :
    InvAt (step machine p b d.advice c).state d.data := by
  obtain ⟨cur,held⟩ := prior
  have ok := go.1
  have ran := go.2.2.1
  match top : c.live.stack with
  | [] => rw [top] at ok; contradiction
  | .block w::sp =>
    rw [top] at cur
    obtain ⟨src,v,code,tracked,tail⟩ := cur
    simp only [step,top,dispatch] at ran ⊢
    simp only [top,effectAt] at ok
    cases found : machine.fetch w with
    | none => exact ⟨fresh tail,held⟩
    | some pair =>
      obtain ⟨x,next⟩ := pair
      rw [found] at ran ok
      rw [fetched found] at code
      simp only [fetch] at ran ⊢
      split at ran
      · contradiction
      · rename_i wait
        rw [if_neg wait]
        split at ran
        · contradiction
        · rename_i ticks
          rw [if_neg ticks]
          exact paid all code tracked tail held ok
  | .loop l q first::sp =>
    rw [top] at cur
    have plain : Stack c.live.stack := by rw [top]; exact cur
    obtain ⟨seen,rest⟩ := cons.mp cur
    simp only [Plain] at seen
    simp only [step,top,dispatch]
    cases q <;> simp only [phaseStep]
    case top =>
      split
      · exact ⟨fresh plain,held⟩
      · exact ⟨fresh (cons.mpr ⟨seen.1,cons.mpr ⟨seen,rest⟩⟩),held⟩
    case head =>
      split
      · exact ⟨fresh plain,held⟩
      · split
        · exact ⟨fresh (cons.mpr ⟨seen.2,cons.mpr ⟨seen,rest⟩⟩),held⟩
        · exact ⟨fresh rest,held⟩
    case body => exact ⟨fresh (cons.mpr ⟨seen,rest⟩),held⟩

theorem along (all : All p) (prior : InvAt c t)
    (path : Live machine engine p f b n c t z s) : InvAt z s := by
  induction path with
  | here => exact prior
  | more go _ ih => exact ih (advance all prior go)

theorem trace (all : All p) (begins : Begins p fid args b f c m)
    (path : Live machine engine p f b n c (boot f fid m b input) z s) : InvAt z s := by
  have first := begins.2.2.1
  simp only [beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at first
  obtain ⟨g,here,code,body,rfl⟩ := first
  exact along all ⟨fresh (opened (all _ _ _ here body)),by simp [Saved]⟩ path

abbrev needs : Needs := fun _ _ _ store actual => Disjoint store actual

theorem paidCalls (all : All p) (begins : Begins p fid args b f c m) :
    Obliged needs p f b c (boot f fid m b input) := by
  intro n z s path w sp x next dst i actual ghosts caller callee top found kind _ _
  have cur := (trace all begins path).1
  rw [top] at cur
  obtain ⟨src,v,code,tracked,_⟩ := cur
  rw [fetched found] at code
  have passed := (head code).1
  rw [kind] at passed
  exact disjoint tracked passed

#print axioms paid
#print axioms advance
#print axioms trace
#print axioms paidCalls
end Makoto.S1.Raw.Full.Calls.Partition
