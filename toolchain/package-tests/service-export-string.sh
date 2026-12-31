# The header of examples/norito/native_string under language 0.1 has the bytes
# that the toolchain of language 0.1 wrote. The package links the pinned
# release of norito, which libraries/checkout.py exports. The linked
# repositories are only read.
. "$here/lib.sh"
python=${PYTHON:-python3}
"$python" -c 'import sys; sys.exit(sys.version_info < (3, 11))' 2> /dev/null || skip 'because the export of the libraries needs Python 3.11'
for name in norito sha2 simdutf8; do
    git -C "$root/libraries/$name" rev-parse --git-dir > /dev/null 2>&1 || skip "because this checkout has no Git objects of libraries/$name"
done
example=examples/norito/native_string
mkdir -p $example/src
for name in Kamotsu.toml src/strings.mkt src/strings.spec.mkt; do cp "$root/$example/$name" $example/$name; done
# The example has moved to language 0.2 since.
once $example/Kamotsu.toml 'makoto = "0.2.0"
proof_profile = "makoto-linear/4"' 'makoto = "0.1.0"
proof_profile = "makoto-linear/3"'
(cd "$root" && "$python" -B libraries/checkout.py --export-release norito "$work/libraries") > export 2>&1 ||
    { cat export >&2; echo "$0: cannot export norito" >&2; exit 1; }
tool=$makotoc
run emit-c --header $example
must cmp "$log/$step.out" "$fixtures/services_x1/golden/native_string.h"
note 'the header of language 0.1'
