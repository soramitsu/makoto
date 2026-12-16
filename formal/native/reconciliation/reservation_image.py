"""Read the reservation call chain from the pinned bounded ARM64 relink.

The linked image supplies data only. The execution model stops at the
validated malloc and free stubs, before dynamic lookup or allocator code.
"""
from hashlib import sha256

if __package__:
    from . import boundary_image, boundary_storage, bridge_image, lifetime_image
else:
    import boundary_image
    import boundary_storage
    import bridge_image
    import lifetime_image

require = boundary_image.require
PINS = {
    "scratch": "1ef8f44b46169f49237a7125de42efaaaeb8ddc3be09737d07ff6726988512e7",
    "drop": lifetime_image.BODY,
    "finish_grow": "a8d674f087052f9dfd89b410de6cfbd49c6822a133e9adcaf1e8dd90210e3b5f",
    "try_reserve_exact": "5a0c40d7617c322ff2e44e9e5e7d01de6632527831e681449263e0132456bf84",
    "_malloc": "0d4d5f8fdce24b10106c1b1ecda4b6b7ef23a5ae2c3f91b53c21312b299061f3",
    "_free": lifetime_image.TRAMPOLINE,
}


def load(path) -> dict[str, tuple[int, list[int]]]:
    """Return unslid entry addresses and all instruction words, including bounded."""
    image = boundary_image.arm.Image(path)
    caller = boundary_image.code._code(image, boundary_image.SUFFIX)
    lifetime_image._clean(image, caller[0], len(caller[1])*4)
    boundary_image._bounded(caller[1])
    # Check the whole caller digest and BL #20, including the return edge to
    # #21 and the sentinel test at #24 that chooses between #25 and #270.
    bridge_image.inspect(*caller)
    storage = boundary_storage.check(image)
    result = {"bounded": caller}
    for name, pin in PINS.items():
        if name.startswith("_"):
            entry = storage["imports"][name]
            lifetime_image._clean(image, entry["helper"], 12)
        else:
            entry = storage["functions"][name]
        words = entry["words"]
        lifetime_image._clean(image, entry["start"], 4*len(words))
        require(sha256(boundary_image._packed(words)).hexdigest() == pin,
                "changed reservation code " + name)
        result[name] = entry["start"], words
    lifetime_image._clean(image, storage["binder"]["start"], 24)
    require(image.function(result["drop"][0])[0] == lifetime_image.SYMBOL, "wrong Columns destructor")
    return result
