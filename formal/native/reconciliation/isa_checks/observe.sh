# Functions of the programs in this directory. The callers set z3,
# tools, here and a private working directory. Every function writes files
# there and returns the status of the program that failed.

# A program that ends with 0 must also have written its answer. The Python
# reader refused an empty one with this text.
wrote() { if [ ! -s "$1" ]; then echo 'invalid Core inputs' >&2; return 1; fi; }

# reader OUTPUT PROGRAM ARGS... ; a program that prints its answer
reader() {
    to=$1
    shift
    "$tools/$@" >"$to" || return
    wrote "$to"
}

# session PROGRAM MODE OUTPUT ARGS... ; a program that asks the solver.
# pcode_checks takes its output as the last argument.
session() {
    sh "$here/../solver_terms/run.sh" "$z3" "$tools/$@" || return
    to=$3
    if [ "$1" = pcode_checks ]; then for to in "$@"; do :; done; fi
    wrote "$to"
}

digest() {
    if command -v sha256sum >/dev/null; then sum=$(sha256sum <"$1") || return
    else sum=$(shasum -a 256 <"$1") || return
    fi
    sum=${sum%% *}
    if [ "${#sum}" != 64 ]; then echo "no digest of $1" >&2; return 1; fi
    echo "$sum"
}

# number NAME TEXT ; a version like 4.15.2
number() {
    case $2 in ''|*[!0-9.]*) echo "unknown version $1" >&2; return 1 ;; esac
}

# certificate PROOF SECONDS ; replay the certificate of problem.cnf, or
# produce it with the solver in the variable cadical. receipt.json gets
# the two digests.
certificate() {
    if [ -n "$cadical" ]; then
        sh "$here/../path_evidence.sh" --problem problem.cnf --produce "$1" \
            --cadical "$cadical" --timeout "$2" >receipt.json || return
    else
        sh "$here/../path_evidence.sh" --problem problem.cnf --replay "$1" >receipt.json || return
    fi
    wrote receipt.json
}

# inventory PROOF LABELS ; the directory holds these certificates only.
inventory() {
    xargs "$PATH_CONTROLS" inventory "$1" <"$2" >inventory.txt || return
    if [ "$(cat inventory.txt)" != ok ]; then echo 'unexpected proof data' >&2; return 1; fi
}

# accepted REPORT ; a string in the place of a report is a refusal.
accepted() {
    kind=$(jq -rs 'if length == 1 then .[0] | type else "no report" end' "$1") || return
    case $kind in
        string) jq -r . "$1" >&2; return 1 ;;
        array|object) ;;
        *) echo "invalid report $1" >&2; return 1 ;;
    esac
}

# The solver's version number goes to the variable version.
solver_version() {
    "$z3" --version >version.txt || return
    version=$(sed 's/^Z3 version \([0-9.]*\).*/\1/' version.txt)
    number z3 "$version"
}

# Ask whether the premises of every script have a model, then add its last
# assertion, the negated claim, and ask again. spans.json gets the pairs.
spans() {
    reader span-queries.json isa_checks span-queries || return
    jq -er '.[] | (split("\n") | map(select(. != ""))) as $lines |
        if ($lines[-1] | startswith("(assert (not ")) then . else error("no claim") end |
        "(reset)", "(set-option :timeout 30000)", $lines[:-1][], "(check-sat)", $lines[-1], "(check-sat)"' \
        span-queries.json >spans.smt2 || return
    "$z3" -in <spans.smt2 >spans.txt || return
    wrote spans.txt || return
    jq -Rsc 'split("\n")[:-1] | [range(0; length; 2) as $i | .[$i:$i+2]]' spans.txt >spans.json
}

# addresses REQUEST OUTPUT ; REQUEST is an array of whether the image can
# slide and more objects, and the inventory for a report.
addresses() {
    jq -ce '[[4294967296,544,[1,8,8,8,8,8,8,1]]] + .' "$1" >layout.json || return
    reader layout-queries.json object_layout queries layout.json || return
    jq -er '"(set-option :timeout 30000)", .[0], .[1], (.[2][] | "(push)", ., "(check-sat)", "(pop)")' \
        layout-queries.json >layout.smt2 || return
    "$z3" -in <layout.smt2 >layout.txt || return
    wrote layout.txt || return
    jq -Rsc 'split("\n")[:-1]' layout.txt >layout-answers.json || return
    reader "$2" object_layout report layout.json layout-answers.json
}

# emulator UNICORN builds ./step from the C interface of Unicorn.
emulator() {
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -I "$1/include" "$here/../step_trials/step.c" \
        "$1/lib/libunicorn.a" -lm -lpthread -o step || return
    if [ ! -x step ]; then echo 'no program step' >&2; return 1; fi
}

# steps CASES VERDICTS ; [refusal or null, conditional, memory] for a case
steps() {
    reader trials step_trials requests "$1" || return
    ./step <trials >observations || return
    wrote observations || return
    reader "$2" step_trials verdicts "$1" observations
}

# model checks the output directory of ../pcode_effects/engine.sh in the
# variable engine and writes the measured values to model.json. engine.sh
# records the version and the digests of the .pspec and of translate.
model() {
    if [ ! -f "$engine/engine.json" ]; then echo 'no record of the SLEIGH engine' >&2; return 1; fi
    jq -ces 'if length == 1 then .[0] | [.pypcode, .pspec, .translate] else error("invalid record") end' \
        "$engine/engine.json" >engine.row || return
    if ! jq -e '.[0] == "4.1.0"' engine.row >/dev/null; then echo 'unexpected pypcode version' >&2; return 1; fi
    sla=$(digest "$engine/AARCH64.sla") || return
    if [ "$sla" != 4413de530fd253a480416a1e10a7b503dcc868fbfdff6a7a6f42035d306486df ] ||
            ! jq -e '.[1] == "45784c3d7374bc84aacba3707c5e21fc9b5ac36cce485167a22d72d96dde82c9"' engine.row >/dev/null; then
        echo 'different SLEIGH model' >&2
        return 1
    fi
    program=$(digest "$engine/translate") || return
    if ! jq -e --arg given "$program" '.[2] == $given' engine.row >/dev/null; then
        echo 'different SLEIGH program' >&2
        return 1
    fi
    jq -c --arg sla "$sla" '{pypcode: .[0], sla: $sla, pspec: .[1]}' engine.row >model.json
}

# sleigh WORDS PCODE ; every use of the engine checks it first.
sleigh() {
    model || return
    "$engine/translate" "$engine/AARCH64.sla" <"$1" >"$2" || return
    wrote "$2"
}

# The edited words go to changes.json, each at its own place as
# [REGION, INDEX, OLD, NEW, REASON].
changes() {
    reader changes.json isa_checks changes || return
    if ! jq -se 'length == 1 and (.[0] | length == 13 and (map(.[:2]) | unique | length) == 13)' \
            changes.json >/dev/null; then
        echo 'missing instruction mutation' >&2
        return 1
    fi
}

# Split the three measured bodies from the image after checking them.
bodies() {
    size=$(wc -c <"$1")
    case $(digest "$1") in
        b4199e4afda2724dc80dbb2f1f7f5562a9a0cc3a167855d5a600a8e22bce6052) ;;
        ef043f1f1f51f45bef27c17fa5f2a690fd10e7f16fe32a7eeaacba215958cfe8) ;;
        *) size=1000000 ;;
    esac
    if [ "$size" -gt 540672 ]; then echo 'unrecognized chain image' >&2; return 1; fi
    body closure 12416 281 5dfa17216e9bafd1263743d121675b1995fbacb8e36c058eb35703136955fa73 "$1" || return
    body adapter 67980 77 c077971cd52228f443ff1305a20ee05e044cbf8ad66f1279e7e21e0385f3c693 "$1" || return
    body batch 281040 989 d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180 "$1"
}

body() {
    tail -c +$(($2+1)) "$5" | head -c $((4*$3)) >"$1" || true
    if [ "$(digest "$1")" != "$4" ]; then echo "different instruction region $1" >&2; return 1; fi
}
