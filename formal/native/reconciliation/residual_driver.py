"""64-bit caller equations applied to the freshly checked linked ARM64 symbol.

These modules use Publication.invoke and compare it to Chain.invoke.
The measured Rust caller and FFI extraction are separate audit inputs.
"""
from pathlib import Path

if __package__:
    from . import residual_checked
else:
    import residual_checked

HERE = Path(__file__).resolve().parent
NS = "A64.Residual.Driver"
PRINTS = {
    "ResidualDriver": (NS, "bounds invokeEq slice offsets linked"),
    "ResidualDriverMillion": (NS, "start rechunk exactPrefix schedule million independent"),
    "ResidualDriverViews": (NS, "projected fromColumns rejected service"),
}


def modules(words):
    # Require the same full-image pins as the linked call dependencies.
    residual_checked.modules(words)
    return {name: (HERE / (name + ".lean")).read_bytes() for name in PRINTS}


def mutations(words):
    """Compile these in isolation after the positive run. Each must fail."""
    sources = modules(words)
    changes = {
        "DriverMissingClamp": ("ResidualDriver", "smaller (lo + width) n", "lo + width"),
        "DriverLocalOffset": ("ResidualDriver", "| .refusal start _ used _ => start + used",
                              "| .refusal _ _ used _ => used"),
        "DriverShortTail": ("ResidualDriverMillion", "(blockEnd i - blockStart i).toNat = 16975",
                            "(blockEnd i - blockStart i).toNat = 16974"),
        "DriverStaleBase": ("ResidualDriverViews", "Bytes.address b c lo.toNat 0",
                            "Bytes.address b c 0 0"),
        "DriverShapeSuccess": ("ResidualDriverViews", "  else some (0, 7, m)",
                               "  else some (0, 0, m)"),
    }
    bad = {}
    for name, (source, old, new) in changes.items():
        if sources[source].count(old.encode()) != 1:
            raise ValueError("unexpected caller proof input for " + name)
        bad[name] = sources[source].replace(old.encode(), new.encode())
    return bad
