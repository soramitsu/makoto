#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/kernel_bundle
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
saved=${MAKOTO_TEST_RETAIL_KERNEL:-}
case "$saved" in ""|/*) ;; *) saved=$PWD/$saved ;; esac
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}

# An unknown digest must fail before JSON parsing, source creation, or
# invoking any of the Lean tools. Include the special-file cases.
mkdir tools stage stage/retail stage/transient stage/gmp
cat >tools/lean <<'LEAN'
#!/bin/sh
touch "$STARTED"
exit 2
LEAN
chmod +x tools/lean
export STARTED="$PWD/started" KERNEL_BUNDLE="$bin"
for text in '' '{}' 'not JSON' '{"retail":{"../other":"#eval 1"}}'; do
    printf '%s' "$text" >input
    refuse stage stage input
    grep -q 'unrecognized kernel source bundle' log
    refuse base input
    grep -q 'unrecognized kernel source bundle' log
done
mkfifo fifo
ln -s input link
dd if=/dev/zero of=large bs=1 count=0 seek=12582913 2>/dev/null
for file in input fifo link large stage; do
    if sh "$here/../retail_kernel.sh" --lean-bin tools --bundle "$file" >out 2>err; then exit 1; fi
    grep -q 'invalid kernel bundle' err
    test ! -e started
    test ! -s out
done
test -z "$(find stage -type f -print)"
test ! -e other

# The trajectory caller uses the flat planner on already authenticated
# sources. These synthetic inputs are prepared but never executed.
mkdir flat
printf '%s\n' '{"Top":"import Left\nimport Right\n","Left":"import Root\n","Right":"import Root\n","Root":"import Std\n"}' >graph
"$bin" plan graph flat >actual
printf '0 Root\n1 Left\n1 Right\n2 Top\n' >expected
cmp actual expected
refuse plan graph flat
i=0
for doc in '{"A":"import A\n"}' '{"A":"import Missing\n"}' '{"../other":"x"}' \
           '{"A":"one","A":"two"}' '{"A":1}' '{"":"x"}' '{}'; do
    i=$((i+1))
    mkdir "case$i"
    printf '%s\n' "$doc" >graph
    refuse plan graph "case$i"
done
echo 'Checked source authentication, input kinds, dependencies and import refusals'

if [ -n "$saved" ]; then
    "$bin" stage stage "$saved" >/dev/null
    mkdir copy copy/retail copy/transient copy/gmp
    set -- stage/retail stage/transient stage/gmp
    "$bin" export copy "$@" >/dev/null
    cmp copy/sources.json "$saved"
    for key in HeapFirstData HeapObserved; do
        mv "stage/retail/$key.lean" original
        cp "stage/transient/$key.lean" "stage/retail/$key.lean"
        refuse export stage "$@"
        grep -q 'unrecognized kernel source bundle' log
        mv original "stage/retail/$key.lean"
    done
    for key in retail/SailPiece00 retail/SailPiece32 transient/HeapTransientData gmp/HeapGmpData; do
        cp "stage/$key.lean" original
        printf '\n#eval 1\n' >> "stage/$key.lean"
        refuse export stage "$@"
        grep -q 'unrecognized kernel source bundle' log
        mv original "stage/$key.lean"
    done
    echo 'Reproduced the pinned sources and rejected six substitutions'
fi
