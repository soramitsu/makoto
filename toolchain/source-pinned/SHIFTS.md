# Variable shift bounds

Source model 11 retains model 10's renderer and observation checks.
Coverage 184 adds method 255, recorded as 355 in model selections.
For a product of an integer and a power of two the checker first matches
both occurrences of the product, both integer declarations and the
complete unsigned 32-bit target interval. It then runs the existing
projection checker on each of two smaller claims using all the original
premises. Either the value fits a byte and the exponent is in 0 through
24, or the value fits 16 bits and the exponent is in 0 through 16.
In either case the product is strictly below 2 to the 32nd power.

The fixture covers the inclusive boundaries and the false 25-bit shift
of a byte. Both ordinary and published identities come from the pinned
source. The original identities agree with the independent S0 release.
The altered source has its own pin and a rebound selection for every
changed statement.

In the pinned module_lattice package this proves the two overflow
obligations on the ordinary terms. The five ordinary test assertions
still require independent evidence. Their extra published model
observations are never used as ordinary assumptions.

Run `sh source-shifts-test.sh DERIVE DRIVER KIT` against frozen executables.
