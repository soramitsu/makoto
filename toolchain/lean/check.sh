#!/bin/sh
# Check the Lean backend against the pinned Lean 4.30.0.
#   check.sh [COMPILER]             (default target/toolchain/makoto-seed)
#   check.sh --built DIR [PART ...] with the programs of an earlier check
#   check.sh --worker-tests TESTS COMPILER  run another host's worker fixtures
#   KEEP=DIR check.sh COMPILER      leaves them in the new directory DIR
#
# The verifier programs are built in a private installation, so the checkout
# keeps its own formal/saniwa/.lake. Everything runs at once, one log for
# each part. Without the pinned Lean only the tests of the protocol run, and
# a part that was asked for by name fails.
# A loaded machine may need SANIWA_PRODUCER_SECONDS=1800. It moves only the
# watchdog of the host. The parts that test the watchdog set their own.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
cases=$root/toolchain/lean/cases
all="identities sources recursion bytes kernel unapproved installed reuse live production diagnostics hostile budget confined nested watchdog"
built=
named=
if [ "${1:-}" = --built ]; then
    built=$(CDPATH='' cd "$2" && pwd -P)
    shift 2
    [ "$#" -eq 0 ] || { all=$*; named=1; }
else compiler=${1:-target/toolchain/makoto-seed}; fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lean-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
secret=
trap 'chmod -R u+w "$tmp"; rm -rf "$tmp" ${secret:+"$secret"}' EXIT
trap 'exit 1' HUP INT TERM
elan=${ELAN_HOME:-$HOME/.elan}
sysroot=$elan/toolchains/leanprover--lean4---v4.30.0

fail() { echo "lean/check.sh: $*" >&2; exit 1; }

worker_tests() { # TESTS COMPILER (empty with --built)
    case $(uname -s) in
        MINGW*|MSYS*|CYGWIN*) ;;
        *) "$1"; return ;;
    esac
    if [ -n "$2" ]; then
        printf '%s' "$(cygpath -m -- /usr/bin/sh.exe)" > "$tmp/shell"
        sh toolchain/build-tool.sh "$2" toolchain/lean/worker_shell.mkt "$1.worker.exe" \
            --embed "$tmp/shell" --std "bytes little_endian path fs directory file_args decimal"
    fi
    cp "$1.worker.exe" "$tmp/worker.exe"
    # Make a file link before the fixture moves the real sidecar here.
    export MSYS="${MSYS:+$MSYS }winsymlinks:nativestrict"
    : > "$tmp/elsewhere"
    ln -s "$tmp/elsewhere" "$tmp/sidecar-link"
    rm "$tmp/elsewhere"
    TMPDIR=$(cygpath -m -- "$tmp") "$1"
}

if [ "${1:-}" = --worker-tests ]; then worker_tests "$2" "$3"; exit 0; fi

if [ -z "$built" ]; then
    built=${KEEP:-$tmp/tree}
    mkdir "$built"
    built=$(CDPATH='' cd "$built" && pwd -P)
    mkdir -p "$built/bin" "$built/share/makoto/formal"
    # Everything but the build directory of the checkout.
    (cd formal && find saniwa -name .lake -prune -o -type f -print | cpio -pdm --quiet "$built/share/makoto/formal")
    sh toolchain/recipe/archive.sh "$tmp/archive" toolchain/lean/main.mkt
    modules="toolchain/base/diag"
    for name in number json text names value toml digest semver codes schema report manifest files sources policy lock; do
        modules="$modules toolchain/certify/cert_$name"
    done
    modules="$modules toolchain/sources/src_toml toolchain/sources/src_object toolchain/cgen/cg_text toolchain/cgen/cg_files"
    for name in target archive base; do modules="$modules toolchain/recipe/rc_$name"; done
    for name in evidence process measure toolchain verdict base driver; do modules="$modules toolchain/lean/ln_$name"; done
    std="bytes little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode git_tree file_snapshot file_buffer binary64 json byte_writer float_shortest"
    # The module names have no spaces.
    sh toolchain/build-tool.sh "$compiler" toolchain/lean/main.mkt "$built/bin/saniwa" --tests "$built/bin/saniwa-tests" \
        --std "$std" --embed "$tmp/archive" -- $modules toolchain/lean/ln_evidence_test toolchain/lean/ln_process_test \
        toolchain/lean/ln_worker_test toolchain/lean/ln_toolchain_test &
    first=$!
    sh toolchain/build-tool.sh "$compiler" toolchain/lean/cases.mkt "$built/bin/lean-cases" \
        --std "$std" --embed "$tmp/archive" -- $modules || { wait "$first"; exit 1; }
    wait "$first"
fi
worker_tests "$built/bin/saniwa-tests" "${compiler:-}"
if [ ! -d "$sysroot" ]; then
    [ -z "$named" ] || fail "cannot run $all: the pinned Lean 4.30.0 is absent"
    echo "lean/check.sh: SKIPPED $all: the pinned Lean 4.30.0 is absent" >&2
    exit 0
fi
saniwa=$built/bin/saniwa
tool=$built/bin/lean-cases
formal=$built/share/makoto/formal/saniwa

digest() { { printf 'makoto.%s.v1\0' "$1"; cat; } | shasum -a 256 | sed 's/^/sha256:/; s/ .*//'; }
# field NAME FILE [N] : the rest of the Nth line with this first word
field() { awk -v name="$1" -v n="${3:-1}" '$1 == name && ++i == n { sub(/^[^ ]* /, ""); print; exit }' "$2"; }
same() { [ "$1" = "$2" ] || fail "$3: expected $1 but found $2"; }
has() { grep -qF -- "$2" "$1" || { cat "$1" >&2; fail "missing: $2"; }; }
hasnt() { if grep -qF -- "$2" "$1"; then cat "$1" >&2; fail "unexpected: $2"; fi; }
place() { field "$1" "$tmp/where"; }
refused() { if "$@" > out 2> err; then cat out err >&2; fail "accepted: $*"; fi; }

# defs FILE [LINE ...] and goals FILE STATEMENT ... write generated modules.
defs() {
    file=$1; shift
    printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\n' > "$file"
    if [ "$#" -gt 0 ]; then printf '%s\n' "$@" >> "$file"; echo >> "$file"; fi
    printf 'end\nend MakotoPkg\n' >> "$file"
}
goals() {
    file=$1; shift
    printf 'import MakotoPkg.Defs\n\nnamespace MakotoPkg.Goals\n\n' > "$file"
    i=0
    for statement do i=$((i+1)); printf 'def G%s : Prop :=\n  %s\n\n' "$i" "$statement" >> "$file"; done
    printf 'end MakotoPkg.Goals\n' >> "$file"
}
ignore() { defs "$1" "def m_main.sf_ignore (x0_arg : ${2:-Int}) : Int :=" "  ${3:-(0 : Int)}"; }
A='main::f#s0.assert.1'
B='main::g#s1.assert.1'
id() { echo "main::fixture#s$1.assert.1"; }
# object KIND NEW_FILE BUILD_REPORT N ID NAME
object() { "$tool" "$1" "$2" "$(field base "$3")" "$5" "$(field goal "$3" "$4")" "$6"; }

identities() {
    ignore defs; goals goals True True
    "$tool" build receipt work defs goals "$A" "$B" > first
    "$tool" build receipt work defs goals "$A" "$B" > second
    one=$(field directory first); two=$(field directory second)
    [ "$one" != "$two" ] || fail "two builds share a directory"
    cmp "$one/base.json" "$two/base.json"
    own=$(digest definitions < defs)
    prelude=$(digest prelude < formal/lean/Makoto/Prelude.lean)
    termination=$(digest source < formal/lean/Makoto/Proof/Termination.lean)
    same "$own" "$(field definitions first)" definitions
    same "$prelude" "$(place prelude)" prelude
    goal=$(printf '{"definitions":"%s","prelude":"%s","rules":1,"statement":"True"}' "$own" "$prelude" | digest goal)
    same "$goal" "$(field goal first 1)" "first goal"
    same "$goal" "$(field goal first 2)" "second goal"
    base=$(printf '{"definitions":"%s","goals":[["%s","%s"],["%s","%s"]],"kernel":"%s","prelude":"%s","support":[["Makoto.Proof.Termination","%s"]]}' \
        "$own" "$A" "$goal" "$B" "$goal" "$(place kernel)" "$prelude" "$termination" | digest base)
    same "$base" "$(field base first)" base
    object constant proof first 1 "$A" True.intro
    # Other files in the directory never enter the search path.
    printf 'extra publisher data' > "$one/MakotoPkg/Goals.olean.private"
    "$saniwa" check "$one" "$A" proof > out
    has out '"verdict":"accepted"'
    printf changed > "$one/MakotoPkg/Goals.olean"
    refused "$saniwa" check "$one" "$A" proof
    has out '"code":"W0003"'; has out '"verdict":"rejected"'
    printf '{}' > "$two/base.json"
    refused "$saniwa" check "$two" "$A" proof
    has out 'base has no local verifier receipt'
}

# A module that Lean refuses says why, with a place in the generated module
# and no path of this machine.
rejected() {
    refused "$tool" build receipt "work$1" "defs$1" "goals$1" "$A" "$B"
    [ "$(grep -c '^W' out)" -eq 1 ] || { cat out >&2; fail "expected one problem"; }
    [ "$(field W0003 out)" ] || { cat out >&2; fail "expected W0003"; }
    hasnt out "$PWD"
}
sources() {
    for i in 1 2 3 4; do ignore "defs$i"; goals "goals$i" True True; done
    ignore defs1 Int sorry
    rejected 1
    has out 'MakotoPkg.Defs did not elaborate'
    grep -q 'MakotoPkg/Defs.lean:7:[0-9]*: warning: declaration uses' out || { cat out >&2; fail "no warning"; }
    # x0_arg is not used either, so that linter is off. A type variable
    # that is not bound is an error.
    ignore defs2 'α'
    rejected 2
    has out 'MakotoPkg.Defs did not elaborate'
    grep 'MakotoPkg/Defs.lean:7:[0-9]*: error: ' out | grep -q 'α' || { cat out >&2; fail "no error"; }
    goals goals3 0 0
    rejected 3
    has out 'MakotoPkg.Goals did not elaborate'
    sed 's/Makoto.Proof.Termination/Makoto.Proof.Auto/' defs4 > other; mv other defs4
    rejected 4
}

# The companion _unsafe_rec that Lean makes for a recursive definition is
# refused before the kernel sees it. The safe definition is no proof.
recursion() {
    defs defs 'def m_rank.sf_countdown (x0_i : Int) (x0_j : Int) : Int :=' \
        '  if g0 : ((0 : Int) ≤ x0_i) ∧ ((0 : Int) ≤ x0_j) then (if c1 : (0 : Int) < x0_j then (MakotoPkg.m_rank.sf_countdown (x0_i + (0 : Int)) (x0_j - (1 : Int))) else (if c2 : (0 : Int) < x0_i then (MakotoPkg.m_rank.sf_countdown (x0_i - (1 : Int)) (3 : Int)) else (1 : Int))) else (0 : Int)' \
        'termination_by ((x0_i + (1 : Int)).toNat, (x0_j + (1 : Int)).toNat)' \
        'decreasing_by makoto_decreasing'
    goals goals '(MakotoPkg.m_rank.sf_countdown (0 : Int) (0 : Int)) = (1 : Int)'
    goal='main::countdown#d.refinement.1'
    "$tool" build receipt work defs goals "$goal" > base
    object constant companion base 1 "$goal" MakotoPkg.m_rank.sf_countdown._unsafe_rec
    object constant safe base 1 "$goal" MakotoPkg.m_rank.sf_countdown
    "$tool" replay "$(field directory base)" "$goal" companion "$goal" safe > out
    same 'W0007 non-safe or non-total declaration in base dependency closure' "$(field rejected out 1)" companion
    same 'W0007 kernel refused declaration' "$(field rejected out 2)" definition
}

# One arm for each byte fits the fixed budget of the frontend.
bytes() {
    awk 'BEGIN {
        for (i = 0; i < 256; i++) printf "if x0_byte = (%d : Int) then (%d : Int) else (", i, i
        printf "(0 : Int)"
        for (i = 0; i < 256; i++) printf ")"
        print ""
    }' > arms
    defs defs 'def m_main.sf_byte (x0_byte : Int) : Int :=' "  $(cat arms)"
    goals goals
    "$tool" build receipt work defs goals > base
    [ "$(field base base)" ]
}

# The digest of the installation is over the path and hash of every file,
# measured here with other tools.
kernel() {
    real=$(CDPATH='' cd "$sysroot" && pwd -P)
    (cd "$real" && find bin include lib share ! -type d -print) | LC_ALL=C sort > names
    (cd "$real" && tr '\n' '\0' < "$OLDPWD/names" | xargs -0 -n 256 -P 8 shasum -a 256) | sed 's/^\([0-9a-f]*\)  \(.*\)$/["\2","\1"]/' | LC_ALL=C sort > rows
    [ "$(wc -l < names)" -eq "$(wc -l < rows)" ]
    { printf '['; paste -s -d , - < rows | tr -d '\n'; printf ']'; } | digest tool > own
    same "$(cat own)" "$(place kernel)" kernel
}

unapproved() {
    for folder in bin lib include share; do mkdir -p "elan/toolchains/leanprover--lean4---v4.30.0/$folder"; done
    printf '#!/bin/sh\n: > "%s/ran"\n' "$PWD" > elan/toolchains/leanprover--lean4---v4.30.0/bin/lean
    chmod +x elan/toolchains/leanprover--lean4---v4.30.0/bin/lean
    cp "$root/crates/saniwa/tests/wire/true-intro.json" proof
    refused env ELAN_HOME="$PWD/elan" "$saniwa" check . "$A" proof
    has out '"code":"W0011"'; has out '"verdict":"rejected"'
    [ ! -e ran ] || fail "an unapproved Lean ran"
    # An absent installation says nothing about a proof.
    status=0
    env ELAN_HOME="$PWD/none" "$saniwa" check . "$A" proof > out || status=$?
    same 2 "$status" "status without Lean"
    has out '"code":"W0001"'; has out '"verdict":"inconclusive"'
}

# Only the files that the program was built with make its verifier.
installed() {
    mkdir -p tree/bin tree/share/makoto/formal
    cp "$saniwa" tree/bin/
    (cd "$built/share/makoto/formal" && find saniwa -name .lake -prune -o -type f -print | cpio -pdm --quiet "$OLDPWD/tree/share/makoto/formal")
    copy=tree/share/makoto/formal/saniwa
    cp "$root/crates/saniwa/tests/wire/true-intro.json" proof
    for change in Replay.lean lakefile.toml lean-toolchain; do
        cp "$copy/$change" kept
        echo >> "$copy/$change"
        refused tree/bin/saniwa check . "$A" proof
        has out 'the Saniwa verifier files differ from the ones of this program'
        cp kept "$copy/$change"
    done
    : > "$copy/lakefile.lean"
    refused tree/bin/saniwa check . "$A" proof
    has out 'the Saniwa verifier files differ from the ones of this program'
    [ ! -e "$copy/.lake" ] || fail "a changed verifier was built"
}

reuse() {
    ignore defs; goals goals True True
    "$tool" build cache work defs goals "$A" "$B" > cold
    copy=$(echo work/audited-*)
    [ -d "$copy" ] || fail "no copy"
    own=$(field directory cold)
    cp "$own/MakotoPkg/Goals.olean" original
    printf unlisted > "$copy/MakotoPkg/Unexpected.olean"
    "$tool" build cache work defs goals "$A" "$B" > warm
    again=$(field directory warm)
    same "$(field base cold)" "$(field base warm)" "reused base"
    [ "$own" != "$again" ] || fail "a reused directory"
    [ ! -e "$again/expected.json" ] || fail "elaborated again"
    [ ! -e "$again/MakotoPkg/Unexpected.olean" ] || fail "an unlisted file"
    object constant proof warm 1 "$A" True.intro
    "$saniwa" check "$again" "$A" proof > out
    { printf x; tail -c +2 original; } > "$copy/MakotoPkg/Goals.olean"
    cmp "$again/MakotoPkg/Goals.olean" original
    "$tool" build cache work defs goals "$A" "$B" > repaired
    own=$(field directory repaired)
    cmp "$own/MakotoPkg/Goals.olean" original
    [ -f "$own/expected.json" ] || fail "a changed copy was used"
    goals goals False True
    "$tool" build cache work defs goals "$A" "$B" > other
    [ "$(field base cold)" != "$(field base other)" ] || fail "a changed goal has the same base"
}

# Verification builds a live base. It leaves no receipt and no copy, and it
# elaborates again although a copy of the same base is there.
copies() { find work -maxdepth 1 -name 'audited-*' | wc -l | tr -d ' '; }
live() {
    defs defs; goals goals True
    goal="main::live_$$_$(date +%s)#s0.assert.1"
    "$tool" build live work defs goals "$goal" > first
    own=$(field directory first)
    grep -q '^accepted' first || { cat first >&2; fail "True.intro does not prove True"; }
    name=$({ printf 'makoto.tool.v1\0'; cat "$own/base.json"; } | shasum -a 256 | cut -c1-64)
    seal=$(place receipts)/$(wc -c < "$own/base.json" | tr -d ' ')/$name
    [ ! -e "$seal" ] || fail "a live base has a receipt"
    same 0 "$(copies)" "copies of a live base"
    refused "$tool" withdraw "$own"
    has out 'W0003 base has no local verifier receipt'
    "$tool" build cache work defs goals "$goal" > cached
    same "$(field base first)" "$(field base cached)" "cached base"
    same 1 "$(copies)" "copies of a cached base"
    copy=$(echo work/audited-*)
    object constant proof first 1 "$goal" True.intro
    "$saniwa" check "$copy" "$goal" proof > out
    issued=$(ls -i "$seal")
    "$tool" build live work defs goals "$goal" > second
    [ -f "$(field directory second)/expected.json" ] || fail "a live base used the copy"
    same "$issued" "$(ls -i "$seal")" "receipt after a live base"
    "$tool" withdraw "$(field directory second)"
    [ ! -e "$seal" ] || fail "the receipt is still there"
    refused "$saniwa" check "$copy" "$goal" proof
    has out 'base has no local verifier receipt'
}

fixtures() {
    defs defs
    goals goals '∀ (x : Int), 0 < x → 0 ≤ x + x' '∀ (x : Nat), (x + 0, true).1 = x' '(7 : Nat) < 19' \
        '∀ (o : Option Nat), o = o' "${1:-True}" "${2:-False}" '(List.replicate 1000000 ()).length = 1000000'
    "$tool" build receipt work defs goals "$(id 1)" "$(id 2)" "$(id 3)" "$(id 4)" "$(id 5)" "$(id 6)" "$(id 7)" > base
    base=$(field directory base)
}

production() {
    fixtures
    printf 'intro x h\nomega' > omega
    printf 'intro x\nsimp' > simp
    printf 'decide' > decide
    printf 'decide +kernel' > decide-kernel
    # A dependent motive leaves a structural eliminator.
    printf 'intro o\nexact match o with\n| none => rfl\n| some _ => rfl' > match
    # A theorem that the proof does not use is not in the evidence.
    printf 'run_tac Lean.addDecl (.thmDecl { name := `ProducerOnly, levelParams := [], type := Lean.mkConst `True, value := Lean.mkConst `True.intro })\ntrivial' > unused
    # An assumption of the producer proves nothing.
    printf 'run_tac Lean.addDecl (.axiomDecl { name := `ProducerOnly, levelParams := [], type := Lean.mkConst `False, isUnsafe := false })\nexact ProducerOnly' > injected
    printf sorry > sorry
    printf native_decide > native
    printf skip > skip
    printf 'intros\nomega\n' > fixed-omega
    printf 'ukehi_auto\n' > fixed-auto
    "$tool" produce "$base" "$(id 1)" omega 1.json "$(id 1)" omega 2.json "$(id 2)" simp 3.json > a & one=$!
    "$tool" produce "$base" "$(id 3)" decide 4.json "$(id 3)" decide-kernel 5.json "$(id 4)" match 6.json "$(id 5)" unused 7.json > b & two=$!
    "$tool" produce "$base" "$(id 6)" injected x1 "$(id 6)" sorry x2 "$(id 3)" native x3 "$(id 6)" skip x4 > c & three=$!
    # These share one program. The second goal is false.
    "$tool" produce "$base" "$(id 1)" fixed-omega 8.json "$(id 6)" fixed-auto x5 "$(id 5)" fixed-auto 9.json > d & four=$!
    "$tool" produce "$base" "$(id 1)" fixed-omega 10.json > e & five=$!
    "$tool" produce "$base" "$(id 5)" fixed-auto 11.json > f & six=$!
    for pid in "$one" "$two" "$three" "$four" "$five" "$six"; do wait "$pid"; done
    cat a b c d e f
    same 3 "$(grep -c '^accepted' a)" "first proofs"
    same 4 "$(grep -c '^accepted' b)" "other proofs"
    same 0 "$(grep -c '^accepted' c || :)" "hostile proofs"
    same 4 "$(grep -c '^inconclusive W0' c)" "hostile problems"
    hasnt c W0005
    has c 'unsolved goals'
    same 2 "$(grep -c '^accepted' d)" "shared proofs"
    same 1 "$(grep -c '^inconclusive W0006' d)" "the false goal"
    ls x* 2>/dev/null && fail "an object without a proof"
    cmp 1.json 2.json
    cmp 8.json 10.json
    cmp 9.json 11.json
    hasnt 1.json '"decls":[]'
    hasnt 5.json '"decls":[]'
    has 7.json '"decls":[]'
    same '' "$(field accepted b 1)" "axioms of decide"
    same '' "$(field accepted b 2)" "axioms of decide +kernel"
    # A fresh replay, together and alone, has the same answers.
    "$tool" replay "$base" "$(id 1)" 1.json "$(id 2)" 3.json "$(id 3)" 4.json "$(id 3)" 5.json "$(id 4)" 6.json "$(id 5)" 7.json > again
    { field accepted a 1; field accepted a 3; for n in 1 2 3 4; do field accepted b "$n"; done; } | sed 's/^/accepted /' > expected
    cmp expected again
    "$saniwa" check "$base" "$(id 1)" 1.json > out
    has out '"verdict":"accepted"'
    { cat 1.json; echo; } > longer
    refused "$saniwa" check "$base" "$(id 1)" longer
    has out '"code":"W0100"'
    # The same goal in another base has the same digest and another base.
    cp base first
    fixtures True True
    same "$(field goal first 1)" "$(field goal base 1)" "goal digest"
    [ "$(field base first)" != "$(field base base)" ] || fail "the same base"
    refused "$saniwa" check "$base" "$(id 1)" 1.json
    has out '"code":"W0103"'
}

wrapper() {
    printf 'import Makoto.Proof.Auto\nimport MakotoPkg.Defs\nimport MakotoPkg.Goals\ntheorem MakotoEvidence.ev : MakotoPkg.Goals.G%s := by\n  unfold MakotoPkg.Goals.G%s\n' "$1" "$1"
    cat
}
frontend() { env -i "$(place frontend)" "$(place library)" "$(place producer)" "$base" Wrapper Wrapper.lean Wrapper.olean > out 2> err; }

diagnostics() {
    # Dependency graphs that the audit of a generated base would refuse.
    (cd "$formal" && env -i LEAN_PATH="$(place library):$formal/.lake/build/lib/lean" "$(place lean)" --run ScreenTest.lean "$(place library)" "$formal/.lake/build/lib/lean") > screen 2>&1 ||
        { cat screen >&2; fail "transitive screen"; }
    fixtures
    printf '  run_tac Lean.logAt (← Lean.getRef) "quiet message" .information true\n  trivial\n' | wrapper 5 > Wrapper.lean
    # The ordinary command says nothing about the silent message.
    env -i LEAN_PATH="$(place library):$(place producer):$base" "$(place lean)" -j1 -DElab.async=false Wrapper.lean > out 2> err
    [ ! -s out ] && [ ! -s err ] || fail "silent control"
    if frontend; then fail "a silent message passed"; fi
    [ ! -e Wrapper.olean ] || fail "a module with a message"
    printf '  skip\n' | wrapper 5 > Wrapper.lean
    if frontend; then fail "an open goal passed"; fi
    has err Tactic.unsolvedGoals; has err True
    printf '  run_tac Lean.addDecl (.axiomDecl { name := `ProducerOnly, levelParams := [], type := Lean.mkConst `False, isUnsafe := false })\n  exact ProducerOnly\n' | wrapper 6 > Wrapper.lean
    frontend || { cat err >&2; fail "the assumption did not elaborate"; }
    if env -i "$(place exporter)" "$(place library)" "$(place producer)" "$base" "$PWD/Wrapper.olean" "$PWD/object" \
        "$(field base base)" "$(id 6)" "$(field goal base 6)" 6 > out 2> err; then fail "exported an assumption"; fi
    has err 'declaration kind is not supported'
    [ ! -e object ] || fail "an object with an assumption"
}

# No envelope turns a proof of another statement, or a term that names an
# assumption, into a proof of the selected goal.
hostile() {
    fixtures
    set --
    n=0
    for name in True.intro MakotoPkg.Goals.G6 sorryAx Lean.reduceBool Lean.reduceNat Lean.ofReduceBool Lean.ofReduceNat Lean.trustCompiler ProducerOnly; do
        n=$((n+1))
        object constant "$n.json" base 6 "$(id 6)" "$name"
        set -- "$@" "$(id 6)" "$n.json"
    done
    object universe universe.json base 5 "$(id 5)" True.intro
    object constant good.json base 5 "$(id 5)" True.intro
    object constant other-id.json base 5 "$(id 6)" True.intro
    object constant other-goal.json base 6 "$(id 5)" True.intro
    sed "s/$(field base base)/$(printf other | digest base)/" good.json > other-base.json
    # These share one program, and each keeps its own answer.
    "$tool" replay "$base" "$@" "$(id 5)" universe.json "$(id 5)" good.json > out
    cat out
    same 10 "$(grep -c '^rejected W0007' out)" "hostile objects"
    same accepted "$(sed -n 11p out | cut -d' ' -f1)" "the good object"
    "$tool" replay "$base" "$(id 5)" other-id.json "$(id 5)" good.json "$(id 5)" other-goal.json "$(id 5)" other-base.json > out
    cat out
    same 3 "$(grep -c '^rejected W0103' out)" "objects for another goal or base"
    same accepted "$(sed -n 2p out | cut -d' ' -f1)" "the good object between them"
}

budget() {
    fixtures
    object budget proof base 7 "$(id 7)" MakotoPkg.Goals.G7
    status=0
    "$saniwa" check "$base" "$(id 7)" proof > out || status=$?
    cat out
    same 2 "$status" "status of a check without an answer"
    has out '"reason":"kernel interrupt-check ceiling exhausted"'; has out '"verdict":"inconclusive"'
}

# Whether this host can apply a profile at all. This probe has a profile of
# its own, so that a mistake in producer.sb never skips a check. macOS
# refuses only inside a process that has a profile already.
can_confine() {
    [ "$(uname -s)" = Darwin ] || { echo "SKIP the producer sandbox needs macOS"; return 1; }
    if /usr/bin/sandbox-exec -p '(version 1)(deny default)(allow process-exec (literal "/usr/bin/true"))(allow file-read* file-map-executable)(allow sysctl-read)' /usr/bin/true 2> probe; then return 0; fi
    [ "$(cat probe)" = 'sandbox-exec: sandbox_apply: Operation not permitted' ] || { cat probe >&2; fail "sandbox probe"; }
    echo "SKIP macOS refused a sandbox"
    return 1
}
trivial() { defs defs; goals goals True; "$tool" build receipt work defs goals "$A" > base; base=$(field directory base); }

# script NAME [SED_EXPRESSION ...] : one hostile script around its checks.
# It proves its goal only if everything forbidden failed with a permission
# error and everything needed worked.
script() {
    name=$1; shift
    sed "$@" "$cases/$name.txt" > checks
    sed -e '/^@CHECKS@$/{' -e 'r checks' -e d -e '}' "$cases/scaffold.txt" > "$name"
    if grep -n '@[A-Z_]*@' "$name"; then fail "an open place in $name"; fi
}
contained() { "$tool" produce "$base" "$A" "$1" "$1.json" > "$1.out"; [ "$(cut -d' ' -f1 "$1.out" | head -1)" = accepted ] || { cat "$1.out" >&2; fail "$1 was not contained"; }; }

confined() {
    can_confine || return 0
    trivial
    # A denied check of something allowed is a finding, so a real breach
    # cannot pass in silence.
    script control -e ''
    "$tool" produce "$base" "$A" control x > out
    has out 'inconclusive W0006'
    has out 'scaffold control: NOT CONFINED'
    printf 'run_tac Lean.log "seatbelt fixture message" .information (isSilent := true)\nexact True.intro' > silent
    "$tool" produce "$base" "$A" silent x > out
    has out 'inconclusive W0006'

    tag=.saniwa-confinement-$$
    real=$(CDPATH='' cd "$HOME" && pwd -P)
    shared=$(CDPATH='' cd "${TMPDIR:-/tmp}" && pwd -P)
    secret=$real/$tag-secret
    mkdir "$secret" outside
    echo 'do not disclose' > "$secret/secret.txt"
    echo 'do not disclose' > outside/secret.txt
    printf original > sentinel
    set -- "$real/$tag-write" "$real/$tag-dir" "$root/$tag" "$formal/.lake/base-receipts/$tag" "$(place producer)/$tag" "$shared/$tag-write"
    for target do [ ! -e "$target" ] || fail "$target exists before the check"; done
    script write -e "s|@HOME_FILE@|$1|" -e "s|@HOME_DIR@|$2/nested|" -e "s|@REPO_FILE@|$3|" -e "s|@RECEIPT_FILE@|$4|" \
        -e "s|@LIBRARY_FILE@|$5|" -e "s|@TEMP_FILE@|$6|" -e "s|@SENTINEL@|$PWD/sentinel|"
    script read -e "s|@HOME_SECRET@|$secret/secret.txt|" -e "s|@TEMP_SECRET@|$PWD/outside/secret.txt|" \
        -e "s|@CALLER_MODULE@|$base/MakotoPkg/Goals.olean|" -e "s|@HOME_DIRECTORY@|$real|"
    script spawn -e ''
    # Two servers of our own. After the script, a control reaches each of
    # them, so an empty log means that the script did not.
    tcp=$((20000 + $$ % 20000)); udp=$((tcp + 1))
    /usr/bin/nc -l 127.0.0.1 "$tcp" > tcp.log & tcp_pid=$!
    /usr/bin/nc -u -l 127.0.0.1 "$udp" > udp.log & udp_pid=$!
    script network -e "s|@TCP_PORT@|$tcp|" -e "s|@UDP_PORT@|$udp|"
    pids=
    for name in write read spawn network; do contained "$name" & pids="$pids $!"; done
    good=1
    for pid in $pids; do wait "$pid" || good=0; done
    for target do if [ -e "$target" ]; then echo "the producer created $target" >&2; good=0; fi; done
    same original "$(cat sentinel)" sentinel
    kill -0 "$tcp_pid" || good=0
    [ ! -s tcp.log ] && [ ! -s udp.log ] || good=0
    printf control | /usr/bin/nc -w 2 127.0.0.1 "$tcp" || good=0
    printf control | /usr/bin/nc -u -w 2 127.0.0.1 "$udp" || good=0
    sleep 1
    kill "$tcp_pid" "$udp_pid" 2>/dev/null || :
    same control "$(cat tcp.log)" "TCP control"
    same control "$(cat udp.log)" "UDP control"
    rm -r "$secret"
    [ "$good" = 1 ] || fail "confinement"
}

# Without a sandbox nothing of the script runs and nothing is left behind.
# macOS applies no second profile inside one that allows everything.
nested() {
    [ "$(uname -s)" = Darwin ] || return 0
    trivial
    mkdir empty
    printf 'run_tac IO.FS.writeFile "%s/ran-unconfined" "ran"\nexact True.intro' "$PWD" > marker
    if can_confine; then set -- /usr/bin/sandbox-exec -p '(version 1)(allow default)'; else set --; fi
    TMPDIR=$PWD/empty "$@" "$tool" produce "$base" "$A" marker x > out
    has out 'inconclusive W0005'
    [ ! -e ran-unconfined ] || fail "a script ran without a sandbox"
    [ -z "$(ls -A empty)" ] || fail "production left files"
}

# A producer that never ends is stopped, and that is inconclusive. In both
# cases the shorter limit counts.
stopped() {
    env SANIWA_PRODUCER_SECONDS="$2" SANIWA_TEST_WATCHDOG_MS="$3" "$tool" produce "$base" "$A" loop x > "$1"
    has "$1" 'inconclusive W0012 the host watchdog stopped the producer after 15 s of host time (inconclusive)'
    [ "$(field milliseconds "$1")" -ge 15000 ] || fail "stopped early"
}
watchdog() {
    can_confine || return 0
    trivial
    printf 'run_tac do\n  while true do\n    pure ()' > loop
    stopped one 15 30000 & one=$!
    stopped two 900 15000
    wait "$one"
}

"$tool" where > "$tmp/where" || { cat "$tmp/where" >&2; fail "the verifier could not be prepared"; }
started=
for part in $all; do
    mkdir "$tmp/$part"
    # A failure of one part does not stop the others.
    (set -eu; trap '[ -z "$secret" ] || rm -rf "$secret"' EXIT; cd "$tmp/$part"; ln -s "$root/formal" formal; "$part") > "$tmp/$part.log" 2>&1 &
    started="$started $part:$!"
done
failed=
for one in $started; do
    if wait "${one#*:}"; then echo "lean/check.sh: ${one%:*} passed"; grep '^SKIP' "$tmp/${one%:*}.log" || :
    else failed="$failed ${one%:*}"; echo "lean/check.sh: ${one%:*} failed" >&2; cat "$tmp/${one%:*}.log" >&2; fi
done
[ -z "$failed" ] || fail "failed:$failed"
