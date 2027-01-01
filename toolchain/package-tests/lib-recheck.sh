# A command with --expect-plan measures the Lean installation again after its
# proof run, and refuses if a file of the approved kernel is another one. The
# installation is a private copy. Change it either at approval or after the
# proof stage has authenticated it. RECEIPTS is where the tool keeps receipts of
# the compiled modules that it trusts later. An installed tool has it beside
# itself. Another directory would make every check for no receipt pass.
# shellcheck shell=sh
# shellcheck disable=SC2154
. "$here/lib.sh"
lean=toolchains/leanprover--lean4---v4.30.0
[ -x "$elan/$lean/bin/lean" ] || skip 'because the pinned Lean 4.30.0 is not installed'
prefix=$(dirname "$(dirname "$tool")")
verifier=$prefix/share/makoto/formal/saniwa
if [ -d "$verifier" ] && [ -z "${RECEIPTS:-}" ]; then
    # issued_none compares the entire receipt directory. Give each part
    # its own verifier so concurrent checks cannot issue receipts here.
    private=${log%/*}/installed
    mkdir -p "$private/bin" "$private/libexec"
    cp "$tool" "$makotoc" "$private/bin/"
    cp -R "$prefix/libexec/makoto" "$private/libexec/"
    (cd "$prefix" && find share/makoto/formal/saniwa -name .lake -prune -o -print |
        cpio -pdm --quiet "$private")
    tool=$private/bin/${tool##*/}
    makotoc=$private/bin/${makotoc##*/}
    verifier=$private/share/makoto/formal/saniwa
    must test -f "$verifier/lakefile.toml"
fi
[ -d "$verifier" ] || verifier=$root/formal/saniwa
receipts=${RECEIPTS:-$verifier/.lake/base-receipts}
installed=$(CDPATH='' cd "$elan/$lean" && pwd -P)
mkdir -p elan/toolchains
# A clone where the file system has them. The source is no link, so that the
# file that is added below is not added to the installation.
/bin/cp -c -R "$installed" "elan/$lean" 2> /dev/null || { rm -rf "elan/$lean"; /bin/cp -R "$installed" "elan/$lean"; }
must test ! -L "elan/$lean"
must test "$(CDPATH='' cd "elan/$lean/lib" && pwd -P)" = "$(pwd -P)/elan/$lean/lib"
added=$work/elan/$lean/lib/added-after-approval
export ELAN_HOME="$work/elan" KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=2
# Several checks expect the same exit status. Keep the step and diagnostics
# in the job log if any of them fails before the transcript is compared.
trap 'if [ "$?" != 0 ] && [ -f said ]; then
    tail -n 1 "$log/index" >&2
    cat said errors >&2
fi' EXIT
# A function that only Lean proves, with a name that no earlier run has used,
# so that no receipt of an earlier run names a base of this one.
counter=count_$$_$(date +%s)
count="spec fn $counter(n: int) -> int decreases n + 1 {
  if n > 0 { 1 + $counter(n - 1) } else { 0 }
}"
new_package() { # DIRECTORY [library]
    mkdir -p "$1/src"
    printf '[package]\nname = "%s"\nversion = "0.1.0"\nedition = "2027"\n\n[toolchain]\nmakoto = "0.1.0"\nproof_profile = "saniwa/0.1"\n' "$1" > "$1/Kamotsu.toml"
    if [ $# = 1 ]; then printf '%s\n\nfn main() {}\n' "$count" > "$1/src/main.mkt"; return; fi
    printf '\n[library]\nmodules = ["%s"]\n' "$1" >> "$1/Kamotsu.toml"
    printf '%s\n' "$count" > "$1/src/$1.mkt"
}
# The approval of a command on the installation as it is.
approve() { # PACKAGE COMMAND ARGUMENT ...
    approve_in=$1 approve_what=$2
    shift 2
    step=approve
    "$tool" --message-format json --package "$approve_in" plan --resolve-tools "$@" > "$log/approve.out" 2> "$log/approve.err" ||
        { cat "$log/approve.out" "$log/approve.err" >&2; exit 1; }
    approved=$(approval "$approve_what")
    must test ${#approved} = 71
}
add() { must test ! -e "$added"; printf added > "$added"; }
# A release authenticates Lean for its goals before starting the proof run.
# Wait for the proof stage itself when testing the check after that run.
watch() { # ACTION PACKAGE ARGUMENT ...
    action=$1 watched=$2
    shift 2
    rm -f stream
    mkfifo stream
    "$tool" --message-format json --package "$watched" "$@" > stream 2> errors &
    child=$!
    gates=0 starts=0
    : > said
    while IFS= read -r text; do
        printf '%s\n' "$text" >> said
        case $text in
        *'"kind":"status"'*'matches --expect-plan'*)
            gates=$((gates+1))
            if [ "$action" = add ]; then add; fi ;;
        *'"kind":"status"'*'proof stage authenticated the approved Lean kernel'*)
            must test "$gates" = 1
            starts=$((starts+1))
            if [ "$action" = later ]; then add; fi ;;
        esac
    done < stream
    status=0
    wait "$child" || status=$?
    must test $gates = 1
    if [ "$action" = add ]; then must test "$starts" = 0; else must test "$starts" = 1; fi
}
messages() { grep '"kind":"diagnostic"' said | grep -v '"severity":"note"'; }
says() { for text do must grep -qF -- "$text" said; done; }
silent() { for text do if grep -F -- "$text" said >&2; then echo "$0: said $text" >&2; exit 1; fi; done; }
none_held='this run issued no receipt for its replay base and kept no copy of it, and no receipt was held for a base with the same contents'
withdrawn='this run issued no receipt for its replay base and kept no copy of it; a receipt held for a base with the same contents, such as a copy cached by a run without approval, is withdrawn'
rechecked() { sed -n 's/.*"kind":"kernel-recheck".*/&/p' said; }
field() { rechecked | sed -n "s/.*\"$1\":\"\\([^\"]*\\)\".*/\\1/p"; }
early() {
    watch add "$@"
    must test "$status" = 1
    grep '"kind":"plan-approval"' said | must grep -q '"matched":true'
    must test "$(messages | sed -n 's/.*"code":"\([^"]*\)".*/\1/p')" = K0007
    says 'refused before the proof run' 'Lean distribution does not match'
    silent '"kind":"kernel-recheck"' '"kind":"check"' '"kind":"release"'
    issued_none
    rm "$added"
}
late() { # WHAT_IT_SAYS_OF_RECEIPTS
    must test "$status" = 1
    grep '"kind":"plan-approval"' said | must grep -q '"matched":true'
    must test "$(messages | sed -n 's/.*"code":"\([^"]*\)".*/\1/p')" = K0007
    messages > message
    for text in 'refused after the proof run' 'after the proof run the Lean installation measures' 'and the plan approved' \
        'nothing was admitted, locked, compiled or published' 'the evidence cache may keep proof bytes this run produced' "$1"; do
        must grep -qF -- "$text" message
    done
    rechecked | must grep -q '"matched":false'
    must test -n "$(field run)"
    must test "$(field approved)" = "$(field run)"
    must test "$(field approved)" != "$(field measured)"
    note 'refused after the proof run: the kernel is not the approved one'
}
passes() {
    must test "$status" = 0
    rechecked | must grep -q '"matched":true'
    must test -n "$(field measured)"
    must test "$(field approved)" = "$(field measured)"
    note 'passed: the kernel is the approved one'
}
held() { find "$receipts" -type f 2> /dev/null | LC_ALL=C sort > "$1" || :; }
# The run that is over issued no receipt.
issued_none() { held now; must test -z "$(comm -13 held now)"; }
bases() { find "$1/target/kamotsu/base" -name base.json 2> /dev/null | LC_ALL=C sort || :; }
# The receipt of a base: its name is the size and the digest of base.json.
receipt_of() {
    find "$receipts" -path "*/$(($(wc -c < "$1")))/$(digest_of tool "$1")" -type f 2> /dev/null || :
}
