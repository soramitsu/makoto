#!/bin/sh
# Install the optional Artin proof dependencies outside the source tree.
# Pins come from the two GitHub release API asset lists, not a download-time
# lookup. Use a fresh MAKOTO_FOUNDATIONS_DIR to replace an installation.
set -eu
case "$#:${1-}" in
    0:) full=yes ;;
    1:--checker-only) full=no ;;
    *) echo "usage: $0 [--checker-only]" >&2; exit 2 ;;
esac
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
base=${MAKOTO_FOUNDATIONS_DIR:-$root/target/reciprocity}
rev=dd6dad148c10d51f94b4d1972d89a4fcaff89314
cft=https://github.com/n-yamaguchi-0729/ClassFieldTheory
manifest=0e277df33e1614de487358dcd8b4b2a3d417497e6aba9c7e1df11297fb92ac4e
lean_rev=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64)
        release=lean-4.36.0-darwin_aarch64
        digest=49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd ;;
    Linux-x86_64)
        release=lean-4.36.0-linux
        digest=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb ;;
    *) echo 'Supported hosts are Apple Silicon and Linux x86_64' >&2; exit 2 ;;
esac

fail() { echo "prepare.sh: $*" >&2; exit 1; }
present() { [ -e "$1" ] || [ -L "$1" ]; }
verify_file() {
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$1")
    else
        sum=$(shasum -a 256 < "$1")
    fi
    [ "${sum%% *}" = "$2" ] || fail "SHA-256 mismatch for $1"
}
download() {
    curl -q --fail --location --retry 3 --proto '=https' --proto-redir '=https' \
        --output "$tmp/$2" "$1/$2"
    verify_file "$tmp/$2" "$3"
}
check_lean() {
    [ -x "$1/bin/lean" ] && [ -x "$1/bin/lake" ] || fail "incomplete Lean at $1"
    case $("$1/bin/lean" --version) in
        "Lean (version 4.36.0, "*"commit $lean_rev, Release)") ;;
        *) fail "unexpected Lean at $1" ;;
    esac
}

# Use only the repositories named by the pinned manifest. Do not consult
# user Git URL rewrites or global package, toolchain or cache directories.
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_ALLOW_PROTOCOL=https
export GIT_TERMINAL_PROMPT=0 GIT_OPTIONAL_LOCKS=0
checkout() {
    git init -q "$1"
    git -C "$1" remote add origin "$2"
    git -C "$1" fetch -q --depth=1 --no-tags origin "$3" < /dev/null
    git -C "$1" checkout -q --detach "$3"
}
check_checkout() {
    [ -d "$1" ] && [ "$(git -C "$1" rev-parse HEAD)" = "$2" ] &&
        git -C "$1" diff --quiet HEAD -- || fail "unexpected source checkout at $1"
}
packages() {
    check_checkout "$1" "$rev"
    verify_file "$1/lake-manifest.json" "$manifest"
    jq -er '.packages[] | [.name, .url, .rev] | @tsv' "$1/lake-manifest.json" > "$tmp/packages"
    while read -r name url commit; do
        package=$1/.lake/packages/$name
        if [ "$2" = fetch ]; then checkout "$package" "$url" "$commit"; fi
        check_checkout "$package" "$commit"
    done < "$tmp/packages"
}
check_artifacts() {
    [ -s "$1/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ] ||
        fail "incomplete Mathlib cache at $1"
    for module in Theorems/ConductorsAndRayClassFields/RayClassIdealNormImageEqArtinKer \
        AlgebraicNumberTheory/RayClass/OrdinaryClassGroupComparison \
        GlobalClassFieldTheory/GlobalClassFields/MathlibFrobeniusHilbertComparison; do
        [ -s "$1/.lake/build/lib/lean/Nyll/ClassFieldTheory/$module.olean" ] ||
            fail "incomplete Nyll cache at $1"
    done
}

mkdir -p "$base"
base=$(CDPATH='' cd "$base" && pwd -P)
tmp=$base/.preparing
mkdir "$tmp" || fail "cannot start isolated setup in $tmp"
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$full" = yes ] && present "$base/cft"; then
    packages "$base/cft" check
    check_artifacts "$base/cft"
fi
if ! present "$base/lean"; then
    download https://github.com/leanprover/lean4/releases/download/v4.36.0 "$release.tar.zst" "$digest"
    tar -xf "$tmp/$release.tar.zst" -C "$tmp"
    check_lean "$tmp/$release"
    present "$base/lean" && fail "destination appeared during setup"
    mv "$tmp/$release" "$base/lean"
fi
check_lean "$base/lean"
echo "$base/lean/bin/lean"
[ "$full" = yes ] || exit 0

if ! present "$base/cft"; then
    checkout "$tmp/cft" "$cft.git" "$rev"
    packages "$tmp/cft" fetch
    mkdir "$tmp/home"
    (
        cd "$tmp/cft"
        env -i PATH="$base/lean/bin:$PATH" HOME="$tmp/home" GIT_ALLOW_PROTOCOL=https \
            GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0 \
            MATHLIB_CACHE_DIR="$tmp/mathcache" MATHLIB_CACHE_BASE_URL=https://cache.mathlib.org \
            "$base/lean/bin/lake" exe cache get
    )
    # The upstream archive is labelled Linux. Only the Lean module tree
    # is needed on either host. Leave generated C and native objects out.
    set --
    if tar --version | grep -q 'GNU tar'; then set -- --wildcards; fi
    while read -r part sha; do
        archive=proof-cache-$part.tar.gz
        download "$cft/releases/download/cache-$rev-linux-x86_64" "$archive" "$sha"
        tar -xzf "$tmp/$archive" -C "$tmp/cft" "$@" '.lake/build/lib/lean/Nyll*'
        rm "$tmp/$archive"
    done <<'PINS'
001 3254c472aae746ecae0eac61819493c11b8faad67e9d0784548e8256ee24ab71
002 8e02d061da94a05ea327ec5f8e2c1a7beecf8016affe1b33a0422a81b4a1eb26
003 9bcc5f9c2b02f505d40803716a2dc9ff487bbfe160a10b67bc7b94358c260fdd
004 6ad307d6dabaa0ef7fd18b590e491428717913ee20eda8fe14bf0043cfe61129
005 117d7e5320f48f29a13f14c2b4a39d516870313811855b4f8f5cbb78aadcfd1c
PINS
    packages "$tmp/cft" check
    check_artifacts "$tmp/cft"
    present "$base/cft" && fail "destination appeared during setup"
    mv "$tmp/cft" "$base/cft"
fi
echo "$base/cft"
