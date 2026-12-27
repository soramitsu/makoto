"""Replay the proofs about vectors and about loans from outside, and compare them with the Rust validator, interpreter and proof goals."""
import data_call as call
import data_loan as loan
import data_slice as slices

FRAME, CHECK, RUN, PLACES = call.FRAME, call.CHECK, call.RUN, loan.PLACES
HEAP, NATIVE, STATIC, MODEL = "DataCallHeap", "DataCallNative", "DataStaticCheck", "DataStaticModel"
VECTOR, ENTRY = "DataVecInstance", "DataEntryInstance"

# A changed definition or statement, and the theorem that must be the first to fail.
PROOFS = {
    "KeptElement": (HEAP,"(xs.dropLast.set j last),k],[],x)","(xs.set j last),k],[],x)",HEAP,"operateCount"),
    "LostTail": (HEAP,"(xs.take j),k],(xs.drop j).flatMap Value.owners,unit)","(xs.take j),k],[],unit)",HEAP,"operateCount"),
    "NoCapacity": (HEAP,"  | .VecPush,[.node (.vec _ c) xs,_] => decide (xs.length < c)\n","",HEAP,"operateHeap"),
    "LaxRecord": ("HeapRecords",'make "vec_push" [exclusive,x] .Unit [] [cmp .Lt','make "vec_push" [exclusive,x] .Unit [] [cmp .Le',
                  "HeapProof","requires_iff"),
    "OwnedCopy": (CHECK,"    | .VecExtendFromSlice => copies p t\n","",NATIVE,"nativeParts"),
    "OtherResult": (CHECK,"| .VecPop => some ([.RefMut],[.Vec t],.Option t)","| .VecPop => some ([.RefMut],[.Vec t],t)",NATIVE,"operateOk"),
    "KeptLength": (STATIC,"!covers q.proj e.2.1.proj || decide (deep e.2.1.proj < depth q elems) }",
                   "!covers q.proj e.2.1.proj || true }",MODEL,"unmeasured"),
    "BareStorage": (STATIC,"(bare || apart h.1 q))) ++ [(q,bare)] }","(bare || apart h.1 q))) ++ [(q,true)] }",MODEL,"emptied"),
    "UncheckedRoom": (PLACES,"!(opOf g).any demands)","(!(opOf g).any demands || true))",PLACES,"sureWithLend"),
    "OnlyPlaces": (PLACES,"theorem placesWithLend (constants : Bool) : Lends (placesWith constants) Sound",
                   "theorem placesWithLend (constants : Bool) : Lends (placesWith constants) fun _ _ _ s args => Disjoint s args",
                   PLACES,"placesWithLend"),
    "EmptiedLoan": (FRAME,"s.live.back.all fun x => intact p g s.live.store x.1","true",RUN,"ensured"),
    "ForgottenEntry": (FRAME,"(seen (s.live.views ++ s.live.back.map (·.1)) 0 s.live.store.locals).isEmpty && v.live","v.live",RUN,"ensured"),
}

# A changed validator, and the programs that only it accepts.
LENGTH = "self.vec_lens.iter().any(|(p, k)| p == place && *k == i)"
KEEPS = "let keeps = elements_only && !matches!(q.proj.last(), Some(Proj::Range(..)));"
SHARED = """if self.mode(place.local) == Some(ParamMode::Ref) {
            self.serr(E_DROPS"""
CHANGED = [f"stale_{name}_{use}" for name in ("callee","popped","replaced","shorter") for use in ("lent","read","write")]
AGAIN = [f"stale_{name}_{use}" for name in ("again","same_again") for use in ("lent","read","write")]
ANOTHER = [f"stale_another_{use}" for use in ("lent","read","write")]
RUNS = {
    "KeptLength": (LENGTH,LENGTH+" || true",["inner_lent","inner_other","inner_range",*AGAIN,*ANOTHER,*CHANGED]),
    "OtherCheck": (LENGTH,"self.vec_lens.iter().any(|(p, _)| p == place && i.0 < u32::MAX)",AGAIN),
    "LentLength": (KEEPS,"let keeps = elements_only || q.local.0 < u32::MAX;",["inner_lent","inner_other","inner_range",*CHANGED]),
    "LentRange": (KEEPS,"let keeps = elements_only;",["inner_range"]),
    "HalfLoan": (loan.WHOLE,loan.WHOLE.replace("if !","if false && !"),["outside_emptied","outside_slice_emptied"]),
    "DroppedLoan": (SHARED,SHARED.replace("if self","if false && self"),["outside_shared_dropped"]),
}


def answer(program, seen, goals):
    """The element is still there."""
    seen[0][4][0][1][2].insert(0,[7,[5,[2,"10","U8"]]])


def referent(program, seen, goals):
    """The caller outside gets nothing back."""
    seen[0][4][0][3][0] = [6]


def contract(program, seen, goals):
    """A push into a vector without room is allowed."""
    push = next(f for f in program["fns"] if f["intrinsic"] == {"Heap":"VecPush"})
    push["requires"][0]["prop"]["kind"]["Binary"][0] = "Le"


def missing(program, seen, goals):
    goals.pop()


VECTORS = call.Packet(
    driver="data_vec.py",
    modules=("DataCallAsk",VECTOR,ENTRY),
    before=(call.VALUES,loan.LOANS,slices.SLICES),
    vm="DataLoanVM.lean",
    family="vectors",
    batches=80,
    proofs=PROOFS,
    runs=RUNS,
    observations={"OtherAnswer":("remove_checked",answer),"OtherReferent":("outside_taken",referent),
                  "OtherContract":("push_checked",contract),"MissingGoal":("remove_checked",missing)},
    ours={},
    together={},
    pin="05a10b8741c86eb727bfc31887d8c9bbdee5ff0d1bea700b873d1b9c61c5372f",
    harness="data_vec.rs",
    goals="data_duty.rs",
    older=slices.SLICES.older)

if __name__ == "__main__":
    call.main(VECTORS,__doc__)
