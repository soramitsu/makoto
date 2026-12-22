# Evidence review for the pinned XNU provider inventory

**Decision on 2026-12-22.** No provider can be credited from the
sources checked here. The [local inventory](../../../README.md)
has 1,635 open groups covering 3,715 uses. That leaves the stack
bound for the 32 original sites unproved. This is an evidence gap.
It does not establish that any real call exceeds its stack.

## What is pinned

The reviewed file is `xnu-13432.61.2~6/RELEASE_ARM64_T6020` with
SHA-256 `94d455e337f6f47d76a198e6961b097403f7a795cb8ab4ce2107ca8e2c7e49dc`.
This identifies the file used by the [caller analysis](../../../../README.md).
Its 602 shared and 1,033 individual requirements, including ten opaque
bodies, are groups derived by that analysis. They are local identifiers.
Any external evidence must explicitly establish the mapping to this
projection.

## Sources checked

- The checkout contains a pinned inventory, synthetic examples and
  test keys. It contains no independently authorized provider packet
  for this scope.
- The [Apple open source release index](https://opensource.apple.com/releases/)
  and [public XNU tags](https://github.com/apple-oss-distributions/xnu/tags)
  yielded no match for the pinned revision. The
  [tag prefix query](https://api.github.com/repos/apple-oss-distributions/xnu/git/matching-refs/tags/xnu-13432)
  returned an empty array at review time. A future source tag would
  still need a correspondence proof for this build and the projection.
- [Apple’s LocalPolicy description](https://support.apple.com/guide/security/contents-a-localpolicy-file-mac-apple-silicon-secc745a0845/web)
  explains the boot measurements in the Image4 manifest, including
  the Boot Kernel Collection. These measurements do not supply stack
  bounds, a provider-to-model correspondence, or the live stack
  available to each caller.

These checks cover the listed sources. They cannot rule out private
evidence or a future release.

## Peak usage and available space

[Apple’s archived kernel programming guidance](https://developer.apple.com/library/archive/documentation/Darwin/Conceptual/KernelProgramming/style/style.html)
discusses limited kernel stack space. It supplies no measurement
of free bytes at these entries. The [separation proof](../../../tight/uniform/space/README.md)
holds the certified inventory fixed while changing the peak or
room. Measuring a run requires the displacement history and its
matching capacity, reserved bytes and prior occupancy. To extend
a result to every execution also requires proof that the data
cover every relevant path and entry context of this build.

## Reproducing the decision

Use the [caller benchmark instructions](../../../../README.md#reproduce)
to verify the native checker, check the input digest and run the
inventory pass. Its four provider columns are open groups, admitted
groups, open uses and covered uses.

```text
providers 1635 0 3715 0
```

The [complete checker](closed/README.md) can validate a candidate
packet against an independently trusted key, generation, image and
projection identity, expected counts, incoming bounds and available
room. The [trust requirements](README.md#trust-boundary) include
coverage of all downstream work, callbacks and reentry. Only an
independent review can justify that the supplied models cover the
actual programs. The test signer and the local file digest cannot
supply that premise. The native controls explicitly withhold the key
or the proof on a full synthetic inventory and require rejection.
