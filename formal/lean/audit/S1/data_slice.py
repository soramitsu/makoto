"""Replay the proofs about slices and compare them with the Rust validator, interpreter and proof goals."""
import data_call as call
import data_goal as goal
import data_loan as loan

ZONE, PLACES, BYTES, INSTANCE = loan.ZONE, loan.PLACES, "DataCallBytes", "DataSliceInstance"

# A changed definition or statement, and the theorem that must be the first to fail.
PROOFS = {
    "ForgottenRange": (ZONE,"some (some (.outside i lo hi))","some none",ZONE,"parted"),
    "ForgottenPair": (ZONE,"some (some (.between lo hi lo' hi'))","some none",ZONE,"parted"),
    "OtherElement": (PLACES,"decide (e = e' ∧ n < 2^64)","decide (n < 2^64)",PLACES,"stretched"),
    "SwappedEnds": (ZONE,"some (some (.outside i lo hi))","some (some (.outside i hi lo))",ZONE,"parted"),
    "AnyKind": (PLACES,"suits p true a t","true",PLACES,"lentPlace"),
    "FixedFuel": (BYTES,"  match decodeAt k bytes with","  match decodeAt 256 bytes with",BYTES,"entryRead"),
    "NoRangeCheck": (INSTANCE,"(rangeCode lo hi).eraseIdx 1","rangeCode lo hi",INSTANCE,"uncheckedInvalid"),
}

# A changed validator, and the programs that only it accepts.
RANGE = "Some((_, _, inits)) => [*lo, *hi].iter().all(|e| {"
INDEX = "matches!(b, InitBy::BoundsCheck(p) if *p == prefix)"
SAME = "        if x == y {\n            continue;"
RUNS = {
    "FreeRange": (RANGE,RANGE.replace("=> ","=> true || "),
                  ["range_half","range_mixed","range_other","range_reversed","range_unchecked"]),
    "OtherIndex": (INDEX,"matches!(b, InitBy::BoundsCheck(_))",["index_other"]),
    "SameRange": (SAME,SAME.replace("x == y","x == y && !matches!(x, Proj::Range(..))"),["range_twice"]),
    "KeptFacts": (loan.KEPT,loan.KEPT.replace("st.clobber(pl, *elements_only)","let _ = (pl, elements_only)"),
                  ["range_check_ended","slice_check_ended"]),
    "DroppedPart": (loan.HOLES+"path",loan.HOLES+"false && path",["range_emptied_lent"]),
    "HalfLoan": (loan.WHOLE,loan.WHOLE.replace("if !","if false && !"),["range_dropped","slice_dropped","slice_emptied"]),
}


def answer(program, seen, goals):
    """The first element is still there."""
    seen[0][4][0][1][1][0] = [7,[5,[2,"10","U8"]]]


def lower(program, seen, goals):
    """The range starts one element later."""
    main = next(f for f in program["fns"] if f["body"] is not None)
    check = next(x["kind"]["RangeCheck"] for x in main["body"] if "RangeCheck" in x["kind"])
    check["lo"]["Const"]["Int"]["value"] = "2"


def missing(program, seen, goals):
    goals.pop()


def exchanged(program, seen, goals):
    goals[0][2].reverse()


SLICES = call.Packet(
    driver="data_slice.py",
    modules=(INSTANCE,"DataBytes",BYTES),
    before=(call.VALUES,loan.LOANS),
    vm="DataLoanVM.lean",
    family="slices",
    batches=100,
    proofs=PROOFS,
    runs=RUNS,
    observations={"OtherAnswer":("slice_whole",answer),"OtherRange":("range_kept",lower),
                  "MissingGoal":("four_loans",missing),"OtherGoal":("ranges_two",exchanged)},
    ours={},
    together={},
    pin="f0bb7df821a008e86baf23e2288e92cbcbe966e139bfc8871ddb10666da28a6e",
    harness="data_slice.rs",
    goals="data_duty.rs",
    older=lambda: {**goal.parents(),**goal.sources()})

if __name__ == "__main__":
    call.main(SLICES,__doc__)
