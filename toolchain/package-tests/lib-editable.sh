# Releases of a root that is edited in place and pins `leaf` from a registry:
# app needs ../local, which needs leaf ^1. Such a certificate has version 3
# and names the digest of the source lock, so it is verified in a checkout
# with that lock and refused elsewhere before anything is compiled.
. "$here/lib.sh"
export KAMOTSU_JOBS=1
from_registry="leaf = {registry = 'example', version = '^1'}"
from_local="local = {path = '../local'}"
manifest() { # NAME DEPENDENCY KIND
    printf "[package]\nname = '%s'\nversion = '1.0.0'\nedition = '2027'\n[toolchain]\nmakoto = '0.1.0'\nproof_profile = 'makoto-linear/3'\n" "$1"
    [ "$3" = program ] || printf "[library]\nmodules = ['%s']\n" "$1"
    printf '[dependencies]\n%s\n' "$2"
}
# A library with one function, which has a contract and two examples, so that
# every package of the graph has goals.
library() { # DIRECTORY NAME DEPENDENCY
    mkdir -p "$1/src"
    manifest "$2" "$3" library > "$1/Kamotsu.toml"
    file "$1/src/$2.mkt" "pub fn $2_value() -> u8 { 12 }"
    file "$1/src/$2.spec.mkt" "pub fn $2_value() -> u8 ensures result == 12;
example $2_value() == 12;
example $2_value() != 11;"
}
# Commit leaf 1.0.0 with a README, which the compiler never reads and the
# digest of the tracked files covers.
publish_leaf() { # README
    [ -d "$repos/leaf/.git" ] || repository leaf
    library "$repos/leaf" leaf ''
    file "$repos/leaf/README" "$1"
    commit leaf 1.0.0
}
# The same sources in DIRECTORY/app and DIRECTORY/local, with leaf from INDEX.
checkout() { # DIRECTORY INDEX
    library "$1/app" app "$from_local"
    library "$1/local" local "$from_registry"
    # The arguments have no blanks.
    # shellcheck disable=SC2046
    json --package "$1/app" fetch $(reviewed "$2")
    must test "$status" = 0
}
lock_of() { echo "sha256:$(digest_of source "$1/Kamotsu.sources.lock")"; }
release() { # PACKAGE NAME ARGUMENT ...
    release_of=$1 release_name=$2
    shift 2
    json --package "$release_of" build --release --unreviewed "$@"
    must test "$status" = 0
    cp "$log/$step.out" "$work/said"
    brief
    out=$(released "$release_of") certificate=$out/$release_name.ofuda artifact=$out/$release_name
}
verify() { # PACKAGE ARGUMENT ...
    verify_in=$1
    shift
    json --package "$verify_in" verify --unreviewed "$certificate" "$artifact" "$@"
    cp "$log/$step.out" "$work/said"
    brief
}
accepted() { verify "$@"; must grep -q '"outcome":"accepted"' "$work/said"; }
# The last command said each of these. A transcript leaves digests out.
said() { for said_text do must grep -qF -- "$said_text" "$work/said"; done; }
# Refused at step 2, with no word of a source, the front end or a proof.
refused_early() { # PACKAGE TEXT ...
    verify "$1"
    shift
    must test "$status" = 1
    must grep -q 'refused at verification step 2' "$work/said"
    said "$@"
    not_compiled
}
not_compiled() {
    if grep '"kind":"status"' "$work/said" | grep -Eq 'inventoried|loading the editable root|"component":"(Makotoc|Saniwa)"'; then
        echo "$0: the package was read first" >&2; exit 1; fi
    note 'nothing was read or compiled first'
}
# A table of a source lock.
table() { awk -v name="[$2]" '/^\[/ { on = $0 == name } on' "$1/Kamotsu.sources.lock"; }
publish_leaf 'tracked documentation'
index "$repos/index.toml" leaf-1.0.0
leaf=$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/leaf-1.0.0")
checkout first "$repos/index.toml"
bound=$(lock_of first/app)
