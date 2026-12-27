#!/bin/sh
# Fast parser and verdict controls. No Lean installation or generated corpus
# is required. Every mutated input starts from an independently accepted one.
set -eu
tests=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
. "$tests/build.sh"
work=$(mktemp -d "${TMPDIR:-/tmp}/lean-inputs.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM HUP
build_producer
build_driver schedule
schedule="$work/schedule/target/debug/lean_schedule"
reject() {
    if "$@" > "$work/out" 2>&1; then
        echo "Unexpectedly accepted $*" >&2
        exit 1
    fi
}
printf 'Lean (version 4.30.0, test)\n' > "$work/version"
printf 'leanprover/lean4:v4.30.0\n' > "$work/pin"
printf '{"packages": [], "other": {"packages": [1]}}\n' > "$work/manifest"
"$producer" 7 "$work/version" "$work/manifest" "$work/pin"
printf 'Lean (version 4.30.1, test)\n' > "$work/bad"
reject "$producer" 7 "$work/bad" "$work/manifest" "$work/pin"
printf 'leanprover/lean4:v4.30.1\n' > "$work/bad"
reject "$producer" 7 "$work/version" "$work/manifest" "$work/bad"
for data in '{}' '{"packages":[1]}' '{"packages":null}' '{"packages":[],"packages":[1]}' \
            '{"other":{"packages":[]}}' '{"packages":[],"bad":}'; do
    printf '%s\n' "$data" > "$work/bad"
    reject "$producer" 7 "$work/version" "$work/bad" "$work/pin"
done
golden="$tests/generated/MakotoPkg/Goals.lean"
"$producer" 3 "$golden" 1 "$appendix"
for edit in 's/autoImplicit := false/autoImplicit := true/' \
            's/theorem MakotoEvidence.ev/theorem Bad.ev/' \
            's/the footer `end\\n/the footer `end \\n/'; do
    sed "$edit" "$appendix" > "$work/bad"
    reject "$producer" 0 "$work/bad"
done
printf 'first\r\n\r\nsecond\r\n  \r\n' > "$work/script"
"$producer" 2 2 "$work/script" > "$work/wrapper"
cat > "$work/expected" <<'END'
import Makoto.Proof.Auto
import MakotoPkg.Defs
import MakotoPkg.Goals
theorem MakotoEvidence.ev : MakotoPkg.Goals.G2 := by
  unfold MakotoPkg.Goals.G2
  first

  second
END
cmp "$work/expected" "$work/wrapper"
for edit in 's/(0 : Int)/0/' 's/(h1 : /(h2 : /' 's/  ∀ (/  ∀ ( : /' \
            's/) →$/)/' 's/def G1 : Prop :=/def G1 : Prop := True/'; do
    sed "$edit" "$golden" > "$work/bad"
    reject "$producer" 4 "$work/bad"
done
printf '\n' > "$work/bad"
cat "$golden" >> "$work/bad"
reject "$producer" 6 "$work/bad" 1
sed 's/def G3 /def G33 /' "$golden" > "$work/bad"
"$producer" 6 "$work/bad" 1
reject "$producer" 3 "$work/bad" 1 "$appendix"

cd "$work"
digest=$(printf 'sha256:%064d' 0)
printf 'suite\n' > inventory
cat > expected <<'END'
suite Defs rejected
suite G1 auto main::a#1
suite G2 script main::b#2
suite G3 open main::c#3
suite G4 open main::d#4
END
cat > goals <<END
G1 main::a#1 overflow $digest
G2 main::b#2 overflow $digest
G3 main::c#3 overflow $digest
G4 main::d#4 overflow $digest
END
cat > refute <<'END'
theorem refute_G3 : ¬ MakotoPkg.Goals.G3 := by
theorem refute_G4 : ¬ MakotoPkg.Goals.G4 := by
END
"$schedule" 0 expected inventory > out
grep -qx 'suite 1' out
"$schedule" 1 expected suite goals 1 refute > out
grep -qx '2 script main::b#2' out
reject "$schedule" 1 expected suite goals 0
sed 's/G4/G3/g' refute > bad
reject "$schedule" 1 expected suite goals 1 bad
sed 's/main::b/main::x/' goals > bad
reject "$schedule" 1 expected suite bad 1 refute
sed 's/suite/different/' inventory > bad
reject "$schedule" 0 expected bad
cat expected expected > bad
reject "$schedule" 0 bad inventory
printf 'unreviewed\n-- @goal main::b#2 %s\nintro\n' "$digest" > bad
reject "$schedule" 2 goals bad
printf -- '-- @goal main::b#2 %s\nintro\n' "$digest" > script
for edit in 's/b#2/a#2/' 's/00$/01/' 's/@goal/@goal /'; do
    sed "$edit" script > bad
    reject "$schedule" 2 goals bad
done
"$schedule" 2 goals script
grep -qx intro 2.proof
reject "$schedule" 2 goals script
"$schedule" 3 auto closed closed
"$schedule" 3 auto closed missing
"$schedule" 3 open open missing
"$schedule" 3 script open closed
reject "$schedule" 3 script open missing
reject "$schedule" 3 script closed closed
reject "$schedule" 3 open closed missing
reject "$schedule" 3 open open closed
reject "$schedule" 3 auto open closed
reject "$schedule" 3 auto closed error
echo 'Producer input and real-goal controls passed'
