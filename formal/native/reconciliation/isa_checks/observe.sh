# Functions of the programs in this directory. The callers set z3,
# tools, here and a private working directory. Every function writes files
# there and returns the status of the program that failed.

session() { sh "$here/../solver_terms/run.sh" "$z3" "$tools/$@"; }

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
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
}

# Ask whether the premises of every script have a model, then add its last
# assertion, the negated claim, and ask again. spans.json gets the pairs.
spans() {
    "$tools/isa_checks" span-queries >span-queries.json || return
    jq -er '.[] | (split("\n") | map(select(. != ""))) as $lines |
        if ($lines[-1] | startswith("(assert (not ")) then . else error("no claim") end |
        "(reset)", "(set-option :timeout 30000)", $lines[:-1][], "(check-sat)", $lines[-1], "(check-sat)"' \
        span-queries.json >spans.smt2 || return
    "$z3" -in <spans.smt2 >spans.txt || return
    jq -Rsc 'split("\n")[:-1] | [range(0; length; 2) as $i | .[$i:$i+2]]' spans.txt >spans.json
}

# addresses REQUEST OUTPUT ; REQUEST is an array of whether the image can
# slide and more objects, and the inventory for a report.
addresses() {
    jq -ce '[[4294967296,544,[1,8,8,8,8,8,8,1]]] + .' "$1" >layout.json || return
    "$tools/object_layout" queries layout.json >layout-queries.json || return
    jq -er '"(set-option :timeout 30000)", .[0], .[1], (.[2][] | "(push)", ., "(check-sat)", "(pop)")' \
        layout-queries.json >layout.smt2 || return
    "$z3" -in <layout.smt2 >layout.txt || return
    jq -Rsc 'split("\n")[:-1]' layout.txt >layout-answers.json || return
    "$tools/object_layout" report layout.json layout-answers.json >"$2" || return
}

# emulator UNICORN builds ./step from the C interface of Unicorn.
emulator() {
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -I "$1/include" "$here/../step_trials/step.c" \
        "$1/lib/libunicorn.a" -lm -lpthread -o step
}

# steps CASES VERDICTS ; [refusal or null, conditional, memory] for a case
steps() {
    "$tools/step_trials" requests "$1" >trials || return
    ./step <trials >observations || return
    "$tools/step_trials" verdicts "$1" observations >"$2" || return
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
