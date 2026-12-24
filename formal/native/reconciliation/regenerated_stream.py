"""Inputs and kernel conclusions for the callback and sparse-bank proofs.

The boot constants and dispatch edge numbers are the frozen inputs of
the earlier retail step checker. They are data-only modules. Never load
an unrecognized module from the evidence directory.
"""
from hashlib import sha256
from pathlib import Path

if __package__:
    from . import sail_preflight as pin
else:
    import sail_preflight as pin

HERE = Path(__file__).resolve().parent
DATA = {
    "RetailBoot": "eccb3b107dc04e7357993094ee9f686ec5dce5227395c65d8f838e024990aebf",
    "HiddenDispatchData": "9cd411411343024440ed90e7a68ca8340e38518b82bdff254d0ce19a6347f335",
}
HEADER = "14cddd2dffc7799508741f706a002439cb05c19c00bf735ec5f916b1b4a44b32"


def inputs(directory):
    return {name: pin.read(directory/(name+".lean"), 1 << 17, digest).decode()
            for name,digest in DATA.items()}


def checked(sources):
    pin.read(HERE/"step_stream.h", 1 << 16, HEADER)
    pin.check(sources.keys() == DATA.keys(), "missing callback proof data")
    for name, digest in DATA.items():
        pin.check(sha256(sources[name].encode()).hexdigest() == digest, "changed "+name)
    return sources


PROOFS = {
    "RetailBackend": ("", ""),
    "RetailRunner": ("", ""),
    "OperationalStep": ("beginReplay next append preserve writeOfChange controls", "000230"),
    "HeapSafety": ("resolved byte bounded noWrap unique disjoint written frame redeemed live retired", "23333333222"),
    "HiddenDispatchData": ("", ""),
    "HiddenDispatch": ("matchBits bitmap modeBit deniedBit layout impossible noClause possible edge represented inactive unrestricted ungated mention bounded effects dispatch scopeOn scope restrictedOn restricted publication controls", "21230333023233333333332"),
    "OperationalMachine": ("get set poke refinement", "0222"),
    "OperationalEffects": ("exactStep faithful actions fault steps bounded static direct independent", "222222223"),
    "OperationalStorage": ("target primitive mediated safe stale heapChange isolated tickBytes scriptBytes cycleBytes changed", "22232332223"),
    "OperationalNormal": ("events trapped sourced accepted rejected runStep decoder controls", "00212221"),
    "RetailBoot": ("", ""),
    "RetailMonitor": ("layout geometry disjoint counter unchanged entries mapping image tableBytes storeRegion configuration writes trajectory controls", "12322233333132"),
    "RetailExecution": ("mode visits fetch actual alternate publication", "333333"),
    "OperationalRetail": ("physical record evidence transfer mediated counters reference alternate publication", "333332233"),
    "OperationalGuard": ("byte accesses domain aligned acceptance permission row coverage guardedStep rejected pinned preflight abort sourced blocked mismatch accepted successor preflightWrites reference publication independent controls", "22203322221222222323330"),
    "RetailISA": ("commit consistent frame", "222"),
    "RetailPublication": ("proposal trace step injective decoded failed word fetch data mapped execution publication independent", "2232332333333"),
    "RetailRefinement": ("projection single ordered memory slots fetch loadEq decoded updatedAt rendered validCommit permit advanceSound recorded publication", "133322223332333"),
    "RetailPacket": ("delta changed distinct sound exact complete progress coverage advanceRun valid instruction reference publication independent", "23223322233333"),
    "SailObserver": ("inverse recover unique canonical slots bounds packet controls", "22233232"),
    "CallbackRecorder": ("rewind sequence recovered injective packet controls", "222231"),
    "CallbackBank": ("loop refreshed sampled packet", "2333"),
    "CallbackMachine": ("unsigned full untouched inserted one all fits capacity successful bounds packet", "22222222233"),
}
