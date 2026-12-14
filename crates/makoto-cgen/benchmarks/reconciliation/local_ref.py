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
