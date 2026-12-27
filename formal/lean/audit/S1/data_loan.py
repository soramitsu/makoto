"""Replay the proofs about loans and compare them with the Rust validator, interpreter and proof goals."""
import data_call as call

FRAME, CHECK, ZONE, PLACES = call.FRAME, call.CHECK, "DataCallZone", "DataCallPlaces"

# A changed definition or statement, and the theorem that must be the first to fail.
PROOFS = {
    "KeptLoan": (FRAME,"    let (v,t) ← take s q slice\n    return (v,[],[(k,some q)],t)","    let (v,_) ← take s q slice\n    return (v,[],[(k,some q)],s)",
                 "DataCallConserve","passed"),
    "LostLoan": (FRAME,"restore views r (← give s q v)","restore views r s","DataCallConserve","restored"),
    "WrittenShared": (FRAME,"require ((touched k).all fun l => !s.live.views.contains l)","require true",
                      "DataCallConserve","performed"),
    "HalfLoan": (CHECK,"| some .RefMut => st.ready ⟨l,[]⟩","| some .RefMut => st.isWhole l","DataCallStep","leaves"),
    "ChangedShared": (CHECK,"(touched k).all (fun l => !(viewsOf f).contains l) &&","","DataCallStep","quietArgs"),
    "ForgottenIndex": (ZONE,"some (some (.differ i j))","some none",ZONE,"parted"),
    "SameField": (ZONE,"| .Field i::a,.Field j::b => if i = j then fork a b else some none",
                  "| .Field _::_,.Field _::_ => some none",ZONE,"parted"),
    "NoConflicts": (PLACES,"  guard (settled args)\n","  guard (settled args ∨ True)\n",PLACES,"placesWithLend"),
    "OwnIndex": (ZONE,"all.all fun x => !x.2 || all.all fun y => !mentions x.1.localId y.1.proj",
                 "all.all fun x => !x.2 || all.all fun y => !mentions x.1.localId y.1.proj || true",PLACES,"placesWithLend"),
    "DroppedPart": (PLACES,"guard (m = .Ref ∧ pre.ready q ∧ suits","guard (m = .Ref ∧ suits",PLACES,"lentPlace"),
    "ConstantType": (PLACES,"constants ∧ m = .Ref ∧ t = .Slice (.Int .U8)",
                     "constants ∧ m = .Ref ∧ t = .Slice (.Int .U16)",PLACES,"lentPlace"),
    "OtherReferent": (PLACES,"pre.ready q ∧ suits p false a t)","pre.ready q)",PLACES,"lentPlace"),
    "NoHole": (PLACES,"return ([(k,q,t)],← st.gap q (sliced p t) (plain p a || !sliced p t))","return ([(k,q,t)],st)",PLACES,"lentPlace"),
    "LostBox": (PLACES,"(plain p t && plain p a) (sliced p t))","(plain p t && plain p a || true) (sliced p t))",PLACES,"refilled"),
    "NoDuty": (PLACES,"theorem placesWithLend (constants : Bool) : Lends (placesWith constants) Sound",
               "theorem placesWithLend (constants : Bool) : Lends (placesWith constants) fun p _ g s args => Asks p g s args",
               PLACES,"placesWithLend"),
    "UncheckedDuty": (PLACES,"  guard ((duties args).isEmpty ∧","  guard (((duties args).isEmpty ∨ True) ∧",PLACES,"sureWithLend"),
}

# A changed validator, and the programs that only it accepts.
CONFLICT = "if path_rel(a, b) == PathRel::Nested {"
WHOLE = """if !st.full(l) {
                        let n = self.lname(l);
                        self.serr(E_DROPS, s, format!("`&mut`"""
KEPT = """            st.clobber(pl, *elements_only);
        }
        self.call_dst(s, dst, target, &occ, &mut st);
        Some(st)
    }

    /// [0.2] `Spawn"""
HOLES = "pre.holes.iter().map(|h| &h.place).find(|h| "
RUNS = {
    "NoConflicts": (CONFLICT,CONFLICT.replace("if ","if false && "),
                    ["copied_mut","mut_copied","mut_mut","mut_shared","place_and_root","place_field_moved",
                     "place_field_twice","place_same_index","shared_moved","shared_mut"]),
    "KeptFacts": (KEPT,KEPT.replace("st.clobber(pl, *elements_only)","let _ = (pl, elements_only)"),
                  ["place_check_deeper","place_check_ended","place_check_other","place_check_root","variant_deeper","variant_ended"]),
    "DroppedPart": (HOLES+"path",HOLES+"false && path",["half_lent","place_field_gone"]),
    "HalfLoan": (WHOLE,WHOLE.replace("if !","if false && !"),["loan_emptied"]),
}


def answer(program, seen, goals):
    seen[0][4][0][1][1] = "8"


def index(program, seen, goals):
    """The loan of the other element."""
    main = next(f for f in program["fns"] if f["body"] is not None)
    args = next(x["kind"]["Call"]["args"] for x in main["body"] if "Call" in x["kind"])
    args[0]["Mut"]["proj"][0]["Index"] += 1


def missing(program, seen, goals):
    goals.clear()


def exchanged(program, seen, goals):
    goals[0][2].reverse()


LOANS = call.Packet(
    driver="data_loan.py",
    modules=(ZONE,PLACES,"DataCallMeet","DataLoanInstance"),
    before=(call.VALUES,),
    vm="DataLoanVM.lean",
    family="loans",
    batches=60,
    proofs=PROOFS,
    runs=RUNS,
    observations={"OtherAnswer":("place_payload",answer),"OtherIndex":("place_payload",index),
                  "MissingGoal":("place_two",missing),"OtherGoal":("place_two",exchanged)},
    ours={},
    together={},
    pin="c5bdef5d9511227dd81cbbb7bc8357047a9c5807b4df9641fa0cb60c268b89f0",
    harness="data_loan.rs",
    goals="data_duty.rs")

if __name__ == "__main__":
    call.main(LOANS,__doc__)
