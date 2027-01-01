#!/bin/sh
# Independent verification of two releases, whole and with one change each.
# usage: verify.sh PROGRAM NEW_DIRECTORY
# rates/ is a library with signed reviews and tiny/ a program with a partial
# entry point and generic functions. The last Rust kamotsu that signed
# releases built both. verify.expected has every line that it wrote with
# --message-format json for the same cases, after the name of the case.
# goals.json, outcomes.json and toolchain.json hold what its front end, its
# goal generator and its proof checker had determined, and native.json the
# record of its backend. For a directory in place of a file the answers are
# those of crates/kamotsu/src/verify.rs at revision ffcb95ce7, "expected a
# regular file".
set -eu
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
mkdir "$2"
cd "$2"
work=$(pwd -P)
# The shell of Git for Windows must not give the program another path than it
# compares with.
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) work=$(cygpath -m -- "$work") ;; esac
a=ea4a6c63e29c520abef5507b132ec5f9954776aebebe7b92421eea691446d22c
b=1398f62c6d1a457c51ba6a4b5f3dbd2f69fca93216218dc8997e416bd17d93ca
printf "[specification]\nreview_attestations = 2\nreviewers = ['ed25519:%s','ed25519:%s']\n" $a $b > two.toml
printf '[policy]\nallow_partial = true\n[specification]\nreview_attestations = 0\n' > partial.toml
printf '[specification]\nreview_attestations = 0\nnegative_examples = 2\n' > examples.toml
{ printf '[policy]\nminimum_stage = "S1"\n'; cat two.toml; } > stage.toml
printf '# note\n[policy]\nminimum_stage = "invalid"\nunknown = 1\n' > bad.toml
printf '[policy]\nkernels = []\n' > latin.toml
printf '# \351\n' >> latin.toml

# The driver has the inputs of one package. $1 is its name.
run() {
    name=$1
    shift
    built=
    [ "$name" = rates ] || built="$here/$name/native.json $work/$name.built"
    # Two words or none.
    # shellcheck disable=SC2086
    "$program" --json verify "$name.ofuda" "$name" "$here/$name/package.json" "$here/$name/core.json" "$here/$name/goals.json" \
        "$here/$name/toolchain.json" --outcomes "$here/$name/outcomes.json" $built "$@"
}

# A case is a directory with a copy of the release.
fresh() { rm -rf case; mkdir case; cp "$name" case/"$name"; cp "$name.ofuda" case; cp -R "$name.evidence" case; }
ask() {
    status=0
    (cd case && run "$name" "$@") > answer 2> errors || status=$?
    [ ! -s errors ] || { cat errors >&2; exit 1; }
    sed "s!$work/case/!!g;s!$work!@!g;s/^/$name $label /" answer >> answers
    echo "$name $label exit $status" >> answers
}
edit() { label=$1; fresh; sed "$2" "$name.ofuda" > case/"$name.ofuda"; shift 2; ask "$@"; }
object() { ls "$name.evidence" | sed -n "${1}p"; }

cases() {
    label=whole; fresh; ask "$@"
    label=longer; fresh; printf x >> case/"$name"; ask "$@"
    label=shorter; fresh; dd if="$name" of=case/"$name" bs=100 count=5 2> /dev/null; ask "$@"
    label=byte; fresh; printf '\001' | dd of=case/"$name" bs=1 seek=1234 conv=notrunc 2> /dev/null; ask "$@"
    label=no-artifact; fresh; rm case/"$name"; ask "$@"
    label=directory; fresh; rm case/"$name"; mkdir case/"$name"; ask "$@"
    label=linked; fresh; mv case/"$name" case/other; ln -s other case/"$name"; ask "$@"
    label=evidence-byte; fresh; e=$(object 2); sed 's/"/_/3' "$name.evidence/$e" > "case/$name.evidence/$e"; ask "$@"
    label=evidence-missing; fresh; rm "case/$name.evidence/$(object 1)" "case/$name.evidence/$(object 3)"; ask "$@"
    label=evidence-extra; fresh; cp "$name.evidence/$(object 1)" "case/$name.evidence/$(object 1 | tr 0-8 1-9)"; ask "$@"
    label=evidence-other; fresh; : > "case/$name.evidence/note"; ask "$@"
    label=evidence-link; fresh; e=$(object 1); rm "case/$name.evidence/$e"; ln -s "$work/$name.evidence/$e" "case/$name.evidence/$e"; ask "$@"
    label=no-evidence; fresh; rm -r "case/$name.evidence"; ask "$@"
    label=no-certificate; fresh; rm case/"$name.ofuda"; ask "$@"
    label=not-json; fresh; echo '{ }' > case/"$name.ofuda"; ask "$@"
    label=newline; fresh; echo >> case/"$name.ofuda"; ask "$@"
    label=bad-policy; fresh; ask --policy "$work/bad.toml"
    label=latin-policy; fresh; ask --policy "$work/latin.toml"
    label=no-policy; fresh; ask --policy "$work/none.toml"
    label=directory-policy; fresh; ask --policy "$work"
    z=0000000000000000000000000000000000000000000000000000000000000000
    edit core "s/\"core\":\"sha256:[0-9a-f]*\"/\"core\":\"sha256:$z\"/" "$@"
    edit build "s/\"build\":\"sha256:[0-9a-f]*\"/\"build\":\"sha256:$z\"/g" "$@"
    edit tree "s/\"tree\":\"sha256:[0-9a-f]*\"/\"tree\":\"sha256:$z\"/" "$@"
    edit goal "s/\"goal\":\"sha256:[0-9a-f]*\"/\"goal\":\"sha256:$z\"/" "$@"
    edit version 's/\("package":{[^}]*"version":"\)[^"]*/\19.9.9/' "$@"
    edit open 's/"status":"proved"/"status":"open"/' "$@"
    edit axiom 's/"axioms":\[\]/"axioms":["Classical.choice"]/' "$@"
    edit profile 's/"saniwa_profile":"[^"]*"/"saniwa_profile":"makoto-linear\/9"/' "$@"
    edit artifact "s/\(\"artifact\":{\"digest\":\"sha256:\)[0-9a-f]*/\1$z/" "$@"
    edit size 's/\("artifact":{[^}]*"size":\)[0-9]*/\177/' "$@"
    edit policy "s/\(\"package_policy\":{\"digest\":\"sha256:\)[0-9a-f]*/\1$z/" "$@"
    edit verdict 's/"verdict":"pass"/"verdict":"fail"/' "$@"
    edit differs 's/"reproducible":true/"reproducible":false/' "$@"
}

name=rates
cp "$here/rates/rates.ofuda" .
cp "$here/rates/core.json" rates
cp -R "$here/rates/rates.evidence" .
cases --policy "$work/two.toml" --reviews "$here/rates/approvals"
label=examples; fresh; ask --policy "$work/examples.toml" --unreviewed
label=stage; fresh; ask --policy "$work/stage.toml" --reviews "$here/rates/approvals"

name=tiny
cp "$here/tiny/tiny.ofuda" .
gzip -dc "$here/tiny/tiny.gz" > tiny
cp tiny tiny.built
cp -R "$here/tiny/tiny.evidence" .
cases --policy "$work/partial.toml" --unreviewed
label=examples; fresh; ask --policy "$work/examples.toml" --unreviewed
edit recipe "s/\(\"recipe\":{\"digest\":\"sha256:\)[0-9a-f]*/\1$z/" --policy "$work/partial.toml" --unreviewed
edit generated "s/\(\"generated_c\":\"sha256:\)[0-9a-f]*/\1$z/" --policy "$work/partial.toml" --unreviewed
edit partial 's/"partial":\["main::main"\]/"partial":[]/' --policy "$work/partial.toml" --unreviewed
# The certificate names the closed tests, which only the root can select.
edit closed 's/"saniwa_profile":"makoto-linear\/4"/"saniwa_profile":"makoto-linear\/5"/' --policy "$work/partial.toml" --unreviewed

diff "$here/verify.expected" answers >&2 || exit 1
echo "verified: $(grep -c ' exit ' answers) cases"
