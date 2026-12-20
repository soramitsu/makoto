import LocalCSecondReturn
import LocalCSecondReply
import LocalCSecondPostTable
import LocalCSnapshotSilent

/-!
From the second caller entry through the reply and ownership commit.
The stamp is the carried serial plus the number of new inputs plus one.
Both the argument loads and the status loads may occur in either order.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Policy Files matchesFiles Eval Inserts)
open LocalCPrepare (Command count Same)
open LocalCAppend (generated sameAnswer)
open LocalCSecondGrant (committed)
open LocalCLookupIO (seq)
open LocalCHash (joinEval joinInserts)
open LocalCReuse (Plan)
open LocalCSnapshot (bytes bytes_append silent)

def success (v : Visible) (rev printRev audit : Bool) (n : Nat) :=
  let body := if audit then watched v rev n else generated v rev
  seq body (seq (returning v audit n)
    (seq (LocalCReply.ordered v audit printRev ⟨2,n+1,false,false⟩) (LocalCCommit.program v)))

variable {v : Visible} {m : Memory} {f g : Files} {base a b : Nat} {c : Command}

namespace Success

theorem emitted (p : Policy) (rev printRev : Bool) (io : matchesFiles f g)
    (call : Call v m base a b c) (bound : base ≤ 2) (ins : c.insert = 1)
    (ok : c.refused ≠ 1) (plan : Plan a b c.key c.val) :
    Inserts v (success v rev printRev false (count c.key c.val))
      (success v rev printRev true (count c.key c.val)) ∧
    ∃ z r w es, Post v z base a b c ∧ matchesFiles r w ∧
      Eval p (success v rev printRev false (count c.key c.val)) m f () z r es ∧
      Eval p (success v rev printRev true (count c.key c.val)) m g () z w es ∧
      bytes 2 es = prefixText ∧ bytes 3 es = statusText (base+count c.key c.val) := by
  obtain ⟨t,run,push⟩ := inserted p rev call bound ins ok
  obtain ⟨add,_,body,same,left,right⟩ := observedBody p rev io call ins run
  have lookup := afterGrowth call ins push
  obtain ⟨w,ret,both⟩ := returned p call push lookup ok
  obtain ⟨_,checks,io',raw,ran⟩ := both.exec _ _ same
  have keep {x n : Nat} (ok : x+n ≤ 880 ∨ 884 ≤ x) : Same t w x n :=
    fun _ _ => ret.same _ (by omega)
  have stay {x n : Nat} (ok : (160 ≤ x ∧ x+n ≤ 864) ∨ (6960 ≤ x ∧ x+n ≤ 7032)) :
      Same m w x n := (pushSame push (by omega)).trans (keep (by omega))
  have flag := (stay (by decide)).wordAt call.flag
  rw [ins] at flag
  have id := (keep (by decide)).wordAt push.id
  have answer := sameAnswer lookup (keep (by decide))
  have lim := limit c.key c.val
  have idx : base+count c.key c.val ≤ 4 := by omega
  have live := grantOpen lim false
  have reply := LocalCReply.inserted v printRev live (by simp)
  obtain ⟨r,s,one,two,files,_⟩ := replyTrace printRev live (by simp)
    ((keep (by decide)).wordAt push.request) id idx flag answer.found p _ _ io'
  have owners : LocalCTableInit.Zero w 256 608 :=
    fun j hj => (stay (x := 256) (n := 608) (by decide) j hj).trans (call.owners j hj)
  obtain ⟨z,commit,owner⟩ := committed p (push.counts.stat.after ret.mapped) answer flag id
    ((stay (by decide)).wordAt call.registry.left.identity)
    ((stay (by decide)).wordAt call.registry.right.identity) owners idx
  obtain ⟨writes,exec⟩ := commit.exec
  have project (d : Nat) (pub : d < 4) :
      bytes d (body ++ (checks ++ (events w printRev (base+count c.key c.val) ++ writes))) =
        bytes d (events w printRev (base+count c.key c.val)) := by
    rw [bytes_append,silent add right io same pub,List.nil_append,bytes_append,
      silent both.inserted ran same io' pub,List.nil_append,bytes_append,
      silent commit.added (exec s) files files pub,List.append_nil]
  refine ⟨joinInserts add (joinInserts both.inserted (joinInserts reply commit.added)),z,r,s,_,
    post call push ret owner plan,files,joinEval left (joinEval raw (joinEval one (exec r))),
    joinEval right (joinEval ran (joinEval two (exec s))),?_,?_⟩
  · exact (project 2 (by decide)).trans (prefixBytes ..)
  exact (project 3 (by decide)).trans (statusBytes ..)

run_cmd do
  checkNativeProofAxioms ``emitted

end Success

end NativeProof.LocalCSecond
