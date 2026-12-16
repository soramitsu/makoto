"""Give the optimized Rust control one writeback per call, including refusals."""
from hashlib import sha256
from pathlib import Path

LOCAL = "681b3a87034dca3726ec756bb4078c6d2aa73d23a4e02562169d760c1f9d1a86"


def local_reference(headroom: bytes) -> bytes:
    """Wrap exactly the pinned headroom loop without changing its body."""
    # mixes also dispatches reference variants, so defer the import.
    if __package__:
        from . import mixes
    else:
        import mixes

    mixes.require(sha256(headroom).hexdigest() == mixes.HEADROOM, "different headroom reference")
    anchor = b"fn ref_record("
    mixes.require(headroom.count(anchor) == 1, "unexpected reference entry")
    wrapper = Path(__file__).with_suffix(".rs.in").read_bytes()
    data = headroom.replace(anchor, wrapper + b"fn accumulate(")
    mixes.require(sha256(data).hexdigest() == LOCAL, "different local accumulator reference")
    return data


DIFFERENCE = "daf7111b9264c2aa776d48c627c2cc09eda4fd20ab6c43125f7659c212b8accb"


def difference_reference(headroom: bytes) -> bytes:
    """Use the same guarded subtraction for the maintenance class only."""
    data = local_reference(headroom).replace(
        b"u128::from(c) + u128::from(w) != u128::from(s)", b"c > s || s - c != w", 1)
    if sha256(data).hexdigest() != DIFFERENCE:
        raise ValueError("different maintenance validator")
    return data


DELTA = "ad6a94453f33f7cfb43b249a6881f3089f96d6b8b6fd8b588673344083c49311"


def delta_reference(headroom: bytes) -> bytes:
    """Give Rust the same two deferred maintenance fields and fast-path bound."""
    here = Path(__file__).resolve().parent
    original = difference_reference(headroom)
    before = (here / "room.rs").read_bytes()
    if original.count(before) != 1:
        raise ValueError("unexpected Rust capacity block")
    program = original.replace(before, (here / "delta.rs.in").read_bytes())
    if sha256(program).hexdigest() != DELTA:
        raise ValueError("changed Rust maintenance delta")
    return program
