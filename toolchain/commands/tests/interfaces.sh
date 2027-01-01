# The interfaces of four examples that do not ask for strict dependencies.
# Their digests are those from before the option existed, from the test
# packages_that_do_not_opt_in_compile_as_before of declared_references.rs.
# The Core and the source digests of the same packages are in the parts
# core-golden and example-NAME of toolchain/package-tests.
. "$tests/lib.sh"
settled() { # PACKAGE MODULE DIGEST ...
    at=$1
    mkdir "$at"
    (cd "$tests/../../../examples/$at" && tar -cf - K*.toml src) | (cd "$at" && tar -xf -)
    json --package "$at" review
    shift
    while [ $# -gt 0 ]; do
        if grep -qF "{\"digest\":\"sha256:$2\",\"module\":\"$1\"}" "$log/$step.out"; then note "$1 has the digest from before"
        else note "$1 has another digest"; fi
        shift 2
    done
}
settled transfer bank d7e21a6ce77bd9b8efebe22491be85f4a969cbd9cae69f7f237e2754b8bba5c1
settled search search 90f586dff86f58ebc572dc9605533b717b155e78a423ef116130cad792f7353f
settled ledger ledger 71faf2979658b300d8d7796f95e604373be89371501305724684c0f134924ecc
settled codec codec 79279af0e79d2c8aac4c2c86ed2efc7c3c3beddcc408ed33f37b401ba72b23b3 \
    wire 834e0b3f87c49d6a05d51ae71c542d1ee1a931c9d88490fdb745e6c7eb2c1936
