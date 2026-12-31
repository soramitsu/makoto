#!/bin/sh
# Offline tests of the copies, reports and recorded results. No prover needed.
#   sh test.sh [TEST...]
# BIN selects the Makoto tools. SANITIZE=1 adds the C sanitizers.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/common.sh"
export BIN="$bin" TOOL="$work/tool"
inventory=$here/inventory.json
tab=$(printf '\t')

# The two goals of the test report
own='{"id": "main::f#s0.bounds.1", "replayed": true, "evidence_profile": "makoto-linear/4", "goal_digest": "digest", "open_reason": null}'
linked='{"id": "library::f#s0.bounds.1", "replayed": true, "evidence_profile": "makoto-linear/4-contract-models/1", "goal_digest": "digest", "open_reason": null}'
linked_row='["library::f#s0.bounds.1","digest",true,"makoto-linear/4-contract-models/1",null]'
own_row='["main::f#s0.bounds.1","digest",true,"makoto-linear/4",null]'
linked_digest=$(printf '[%s]' "$linked_row" | digest)
all_digest=$(printf '[%s,%s]' "$linked_row" "$own_row" | digest)

# report GOALS [EDIT] writes $case/report. EDIT is a sed command.
report() {
    count=$(printf %s "$1" | grep -o '"id"' | wc -l | tr -d ' ')
    {
        echo '{"kind": "status"}'
        printf '{"total": %s, "replayed": %s, "open": 0, "profile": "makoto-linear/4", ' "$count" "$count"
        printf '"definition_admission_error": null, "unadmitted_definitions": [], '
        printf '"source_tree": "tree", "obligations": [%s], "kind": "proof-coverage"}\n' "$1"
    } | sed "${2:-}" > "$case/report"
}
# recorded [EDIT] writes an inventory with the expected result of a driver "one".
recorded() {
    printf '{"compiler": "none", "libraries": {}, "drivers": {"one": {"total": 2, "source_tree": "tree", "expected": "%s", "profile": "makoto-linear/4", "dependencies": "%s"}}}\n' \
        "$all_digest" "$linked_digest" | sed "${1:-}" > "$case/inventory.json"
}
# accepted COUNT and refused MESSAGE check $case/report.
accepted() {
    [ "$("$TOOL" report "$case/inventory.json" one "$case/report")" = "$1" ]
}
refusal() {
    message=$1
    shift
    result=0
    "$@" > "$case/output" 2> "$case/errors" || result=$?
    if [ "$result" -ne 1 ] || ! grep -qF -e "$message" "$case/errors"; then
        echo "Expected the refusal \"$message\", got exit $result:" >&2
        cat "$case/errors" >&2
        return 1
    fi
}
refused() {
    refusal "$1" "$TOOL" report "$case/inventory.json" one "$case/report"
}
# commit DIRECTORY makes a repository with one commit of all files.
commit() {
    git -C "$1" init -q
    git -C "$1" add .
    git -C "$1" -c user.name=test -c user.email=test@localhost -c commit.gpgsign=false \
        commit -q --no-verify -m test
}
# suite writes a copy of these scripts to $case/suite for another inventory.
suite() {
    mkdir "$case/suite"
    cp "$here/common.sh" "$here/verify.sh" "$here/survey.sh" "$here/survey.csv" "$case/suite/"
    cp "$case/inventory.json" "$case/suite/"
}

replay_and_reordered_goals() {
    recorded
    report "$own, $linked"
    accepted 2
    report "$linked, $own"
    accepted 2
}
missing_reference() {
    report "$own, $linked"
    for key in total source_tree expected; do
        recorded "s/\"$key\": [^,]*, //"
        if grep -q "\"$key\"" "$case/inventory.json"; then return 1; fi
        refused 'driver_proofs refused the input.'
    done
}
incomplete_driver_report() {
    recorded
    report "$own, $linked"
    accepted 2
    report "$own, $linked" 's/"source_tree": "tree"/"source_tree": "other"/'
    refused 'Different source tree'
    report "$own, $linked" 's/main::f#/main::another#/'
    refused 'The goals differ from the recorded ones'
}
bad_inventory() {
    recorded
    while IFS="$tab" read -r edit message; do
        report "$own, $linked" "$edit"
        refused "$message"
    done <<EOF
s/"total": 2/"total": 3/${tab}Missing or duplicate goals
s/"replayed": 2/"replayed": 1/${tab}Inconsistent replay counters
s/"open": 0/"open": 1/${tab}Inconsistent replay counters
s/"unadmitted_definitions": \[\]/"unadmitted_definitions": ["x"]/${tab}Unadmitted definitions
s/_error": null/_error": "bad"/${tab}Unadmitted definitions
s/"profile": "makoto-linear.4"/"profile": "different"/${tab}Wrong package proof profile
EOF
}
changed_or_missing_goals() {
    recorded
    changed=$(printf %s "$own" | sed 's/true/false/')
    report "$changed, $linked"
    refused 'open obligations'
    changed=$(printf %s "$linked" | sed 's/"goal_digest": "digest"/"goal_digest": "new"/')
    report "$own, $changed"
    refused 'A linked library goal changed'
    changed=$(printf %s "$linked" | sed 's/"evidence_profile": "[^"]*"/"evidence_profile": "new"/')
    report "$own, $changed"
    refused 'A linked library goal changed'
    changed=$(printf %s "$linked" | sed 's/library::/main::/')
    report "$own, $changed"
    refused 'Missing or duplicate goals'
    report "$own"
    refused 'A linked library goal changed'
    report "$linked"
    refused 'Missing driver goals'
}
copy_rejects_drift_and_preserves_inputs() {
    mkdir -p "$case/source/one"
    printf old > "$case/source/one/main.mkt"
    tree=$("$bin/makoto-package" tree "$case/source/one")
    printf '{"libraries": {"one": {"before": "%s"}}, "drivers": {}}\n' "$tree" > "$case/inventory.json"
    suite
    sh "$case/suite/verify.sh" "$case/source" "$case/out" > "$case/output"
    refusal 'Choose a new destination' sh "$case/suite/verify.sh" "$case/source" "$case/out"
    printf new > "$case/source/one/main.mkt"
    refusal 'The input digest of one differs.' sh "$case/suite/verify.sh" "$case/source" "$case/second"
    [ "$(cat "$case/out/one/main.mkt")" = old ]
    [ ! -e "$case/second" ]
    [ "$(cat "$case/source/one/main.mkt")" = new ]
    refusal 'Keep the output outside' sh "$case/suite/verify.sh" "$case/source" "$case/source/new/out"
    [ ! -e "$case/source/new" ]
    # No stage may stay beside the output.
    [ "$(find "$case" -name 'makoto-drivers.*' | wc -l)" -eq 0 ]
}
# A source file, the patch that repairs it and the digests before and after
repair() {
    mkdir -p "$case/fixed" "$case/source/lib"
    echo fixed > "$case/fixed/main.mkt"
    echo old > "$case/source/lib/main.mkt"
    printf '%s\n' '--- a/main.mkt' '+++ b/main.mkt' '@@ -1 +1 @@' '-old' '+fixed' > "$case/lib.patch"
    before=$("$bin/makoto-package" tree "$case/source/lib")
    after=$("$bin/makoto-package" tree "$case/fixed")
    sum=$(digest < "$case/lib.patch")
}
updated_export_needs_no_second_patch() {
    repair
    cp "$case/fixed/main.mkt" "$case/source/lib/"
    printf '{"libraries": {"lib": {"before": "%s", "after": "%s", "patch": "unused"}}, "drivers": {}}\n' \
        prior "$after" > "$case/inventory.json"
    suite
    sh "$case/suite/verify.sh" "$case/source" "$case/out" > "$case/output"
    [ "$(cat "$case/out/lib/main.mkt")" = fixed ]
}
old_export_needs_its_patch() {
    repair
    printf '{"libraries": {"lib": {"before": "%s", "after": "%s", "patch": "%s"}}, "drivers": {}}\n' \
        "$before" "$after" "$sum" > "$case/inventory.json"
    suite
    mkdir "$case/suite/patches"
    cp "$case/lib.patch" "$case/suite/patches/"
    sh "$case/suite/verify.sh" "$case/source" "$case/out" > "$case/output"
    [ "$(cat "$case/out/lib/main.mkt")" = fixed ]
    [ "$(cat "$case/source/lib/main.mkt")" = old ]
    echo >> "$case/suite/patches/lib.patch"
    refusal 'Wrong patch' sh "$case/suite/verify.sh" "$case/source" "$case/second"
    [ ! -e "$case/second" ]
}
git_pin_must_include_the_fix() {
    repair
    commit "$case/source/lib"
    revision=$(git -C "$case/source/lib" rev-parse HEAD)
    # The patch would repair the commit, but it must not be used.
    printf '{"libraries": {"lib": {"revision": "%s", "before": "%s", "after": "%s", "patch": "%s"}}, "drivers": {}}\n' \
        "$revision" "$before" "$after" "$sum" > "$case/inventory.json"
    suite
    mkdir "$case/suite/patches"
    cp "$case/lib.patch" "$case/suite/patches/"
    refusal 'The input digest of lib differs.' sh "$case/suite/verify.sh" "$case/source" "$case/out"
    [ ! -e "$case/out" ]
    # The commit counts, not the working file.
    sed "s/\"after\": \"$after\"/\"after\": \"$before\"/" "$case/inventory.json" > "$case/suite/inventory.json"
    echo changed > "$case/source/lib/main.mkt"
    sh "$case/suite/verify.sh" "$case/source" "$case/out" > "$case/output"
    [ "$(cat "$case/out/lib/main.mkt")" = old ]
}
missing_or_unexpected_sources() {
    repair
    printf '{"libraries": {"lib": {"before": "%s"}}, "drivers": {}}\n' "$before" > "$case/inventory.json"
    suite
    sh "$case/suite/verify.sh" "$case/source" "$case/out" > "$case/output"
    # Without a revision the library must be a plain directory.
    mkdir "$case/source/lib/.git"
    refusal 'Expected an exported directory' sh "$case/suite/verify.sh" "$case/source" "$case/new"
    rmdir "$case/source/lib/.git"
    mv "$case/source/lib" "$case/source/other"
    refusal 'Missing library' sh "$case/suite/verify.sh" "$case/source" "$case/new"
    ln -s other "$case/source/lib"
    refusal 'Missing library' sh "$case/suite/verify.sh" "$case/source" "$case/new"
    ln -s nothing "$case/new"
    refusal 'Choose a new destination' sh "$case/suite/verify.sh" "$case/source" "$case/new"
    [ ! -e "$case/new" ]
}
survey_assembly() {
    repair
    commit "$case/source/lib"
    revision=$(git -C "$case/source/lib" rev-parse HEAD)
    short=$(printf %.8s "$revision")
    root=$case/checkout
    mkdir -p "$root/libraries/patches" "$root/examples/norito" "$root/std"
    echo example > "$root/examples/norito/main.mkt"
    echo std > "$root/std/lib.mkt"
    cp "$case/lib.patch" "$root/libraries/patches/lib-$short-port.patch"
    pins() {
        printf '[libraries.lib]\nurl = "https://github.com/soramitsu/makoto-lib.git"\nrevision = "%s"\nsha256 = "%s"\n' "$revision" "$1" \
            > "$root/libraries/sources.toml"
        printf '[lib]\nrevision = "%s"\npatch_sha256 = "%s"\n' "$2" "$3" > "$root/libraries/patches/ports.toml"
        commit "$root"
        rm -rf "$root/libraries/lib"
        cp -R "$case/source/lib" "$root/libraries/lib"
    }
    assemble() { sh "$here/survey.sh" "$case/$1" --prepare-from "$root"; }
    pins "$before" "$revision" "$sum"
    # Working files don't count.
    echo changed > "$root/std/lib.mkt"
    echo changed > "$root/libraries/lib/main.mkt"
    assemble tree > "$case/output"
    [ "$(cat "$case/output")" = "Prepared $case/tree" ]
    [ "$(cat "$case/tree/std/lib.mkt")" = std ]
    [ "$(cat "$case/tree/examples/norito/main.mkt")" = example ]
    [ "$(cat "$case/tree/libraries/lib/main.mkt")" = fixed ]
    [ ! -e "$case/tree/libraries/lib/.git" ]
    refusal 'Choose a new destination' assemble tree
    mv "$root/libraries/lib" "$case/lib"
    refusal 'Missing independent checkout' assemble new
    mv "$case/lib" "$root/libraries/lib"
    rm -rf "$root/libraries/lib"
    pins "$after" "$revision" "$sum"
    refusal 'Wrong source digest for lib' assemble new
    rm -rf "$root/libraries/lib"
    pins "$before" 0000000000000000000000000000000000000000 "$sum"
    refusal 'invalid development patch list, revision or digest' assemble new
    rm -rf "$root/libraries/lib"
    pins "$before" "$revision" "$after"
    refusal 'invalid development patch list, revision or digest' assemble new
    [ ! -e "$case/new" ]
    [ "$(find "$case" -maxdepth 1 -name 'makoto-drivers.*' | wc -l)" -eq 0 ]
}
wrong_use() {
    use() {
        result=0
        "$@" > "$case/output" 2> "$case/errors" || result=$?
        [ "$result" -eq 2 ]
        grep -q '^usage: ' "$case/errors"
        [ ! -s "$case/output" ]
    }
    use sh "$here/verify.sh"
    use sh "$here/verify.sh" "$case"
    use sh "$here/verify.sh" "$case" "$case/new" more
    use sh "$here/verify.sh" "$case" "$case/new" --ports
    use sh "$here/verify.sh" "$case" "$case/new" --unknown x
    use sh "$here/survey.sh"
    use sh "$here/survey.sh" "$case/new"
    use sh "$here/survey.sh" "$case/new" --prepare-from "$case" --package libraries/adler2
    use sh "$here/survey.sh" "$case/new" --kamotsu
    use sh "$here/records.sh"
    use sh "$here/readers.sh"
    refusal 'libraries/new is not a package of the survey.' \
        sh "$here/survey.sh" "$case/new" --prepare-from "$case" --kamotsu "$here/test.sh" --package libraries/new
    refusal 'new is not one of the ten drivers.' sh "$here/records.sh" "$case" new
    [ "$(sh "$here/records.sh" --list | wc -l)" -eq 10 ]
    [ ! -e "$case/new" ]
}
inventory_uses_catalogue_revisions() {
    root=$here/../..
    if [ ! -e "$root/sources.toml" ]; then
        echo "  skipped without sources.toml"
        return 0
    fi
    "$bin/makoto-package" source-pins "$root/sources.toml" > "$case/pins"
    "$bin/makoto-package" port-pins "$root/sources.toml" "$root/patches" > "$case/ports"
    "$TOOL" libraries "$inventory" > "$case/libraries"
    awk 'FILENAME ~ /pins$/ { pin[$1] = $2; next }
        FILENAME ~ /ports$/ { port[$1] = $2 " " $3; next }
        $2 != "-" && pin[$1] != $2 { print "  " $1 " is at " $2 " here and at " pin[$1] " in sources.toml"; bad = 1 }
        $3 != "-" && port[$1] != $2 " " $3 { print "  " $1 " has another port in ports.toml"; bad = 1 }
        END { exit bad }' "$case/pins" "$case/ports" "$case/libraries"
}
library_only_reports_are_checked() {
    recorded "s/\"total\": 2/\"total\": 1/; s/$all_digest/$linked_digest/"
    report "$linked"
    refused 'Missing driver goals'
    # The same report for a package that is not a driver
    row() {
        awk -F , -v digest="$1" 'BEGIN { OFS = "," }
            $1 == "libraries/adler2" { found = 1; $0 = $1 ",1,0,,1,1,0,makoto-linear/4,tree," digest }
            { print } END { exit !found }' "$here/survey.csv" > "$case/survey.csv"
    }
    row "$linked_digest"
    [ "$("$TOOL" package "$inventory" "$case/survey.csv" libraries/adler2 "$case/report")" = 1 ]
    row stale
    refusal 'The goals differ from the recorded ones' \
        "$TOOL" package "$inventory" "$case/survey.csv" libraries/adler2 "$case/report"
}
full_survey() {
    "$TOOL" survey "$inventory" "$here/survey.csv" > "$case/packages"
    [ "$(wc -l < "$case/packages")" -eq 167 ]
    "$TOOL" drivers "$inventory" > "$case/drivers"
    [ "$(wc -l < "$case/drivers")" -eq 33 ]
    [ "$(awk '{ total += $2 } END { print total }' "$case/drivers")" -eq 467209 ]
    # Open and all goals of the first survey, rows with an earlier result, goals now
    sums=$(awk -F , 'NR > 1 { open += $3; goals += $2; matched += $5; now += $6 }
        END { print open, goals, matched, now }' "$here/survey.csv")
    [ "$sums" = '105 1653825 1652884 1695716' ]
    [ "$(grep '^examples/' "$case/packages" | tr '\n' ' ')" = 'examples/norito examples/norito/native_string ' ]
}
survey_refuses_drift() {
    while IFS="$tab" read -r edit message; do
        sed "$edit" "$here/survey.csv" > "$case/survey.csv"
        if cmp -s "$here/survey.csv" "$case/survey.csv"; then return 1; fi
        refusal "$message" "$TOOL" survey "$inventory" "$case/survey.csv"
    done <<EOF
\$d${tab}Incomplete survey
5p${tab}invalid survey entry
s/^examples.norito,/examples\\/other,/; s/^libraries.sm2.conformance,/libraries\\/new,/${tab}unexpected baseline change
s/^\\(examples.norito,[^,]*,0,,[^,]*,[^,]*,\\)0/\\11/${tab}incomplete result
s/^\\(examples.norito,\\)2862/\\12861/${tab}unexpected baseline change
s/^examples.norito,/\\/examples\\/norito,/${tab}invalid survey entry
s/^examples.norito,/..\\/norito,/${tab}invalid survey entry
/^libraries.sm2.conformance,/s/,841,/,842,/${tab}driver drift
/^libraries.sm2.conformance,/s/,838,/,837,/${tab}driver baseline drift
1s/prior_open/open_before/${tab}The survey has other columns.
2s/,[^,]*\$//${tab}A survey row is incomplete.
EOF
}
prover_protocol() {
    recorded
    report "$own, $linked"
    suite
    mkdir "$case/libraries"
    # The wrapper records its arguments and settings. The prover prints the report.
    cat > "$case/wrapper" <<'EOF'
#!/bin/sh
printf '%s\n' "$KAMOTSU_EVIDENCE_CACHE" "$KAMOTSU_JOBS" "$@" > "${0%/*}/called"
exec "$@"
EOF
    cat > "$case/prover" <<'EOF'
#!/bin/sh
cat "${0%/*}/report"
exit "$(cat "${0%/*}/status")"
EOF
    chmod +x "$case/wrapper" "$case/prover"
    echo 0 > "$case/status"
    real=$(CDPATH='' cd "$case" && pwd -P)
    replayed() {
        rm -rf "$case/out"
        sh "$case/suite/verify.sh" "$case/libraries" "$case/out" --kamotsu "$case/prover" \
            --slot "$case/wrapper" --package one
    }
    replayed > "$case/output"
    grep -q '^one   2 replayed, no open goals$' "$case/output"
    grep -q '^1 programs, 2 replayed including repeated dependencies$' "$case/output"
    printf '%s\n' off 2 "$real/prover" --package "$real/out/one" --message-format json proof-coverage |
        cmp - "$case/called"
    mv "$case/report" "$case/good"
    : > "$case/report"
    refusal 'Missing report' replayed
    { cat "$case/good"; echo; cat "$case/good"; } > "$case/report"
    refusal 'isn'\''t a JSON object' replayed
    cat "$case/good" "$case/good" > "$case/report"
    refusal 'Duplicate report' replayed
    # A carriage return ends a line, alone or before a line feed.
    sed "s/\$/$(printf '\r')/" "$case/good" > "$case/report"
    accepted 2
    sed "s/, \"profile\"/,$(printf '\r') \"profile\"/" "$case/good" > "$case/report"
    refused 'isn'\''t a JSON object'
    sed "s/\"kind\": \"status\"/&, \"note\": \"$(printf '\377')\"/" "$case/good" > "$case/report"
    refused 'isn'\''t a JSON object'
    cp "$case/good" "$case/report"
    echo 1 > "$case/status"
    refusal 'one failed (1)' replayed
    echo 0 > "$case/status"
    cat > "$case/prover" <<'EOF'
#!/bin/sh
echo >> "$0"
cat "${0%/*}/report"
EOF
    refusal 'The prover changed during the replay.' replayed
    refusal 'two is not a known driver.' sh "$case/suite/verify.sh" "$case/libraries" "$case/new" \
        --kamotsu "$case/prover" --package two
    refusal 'Select known drivers and a prover.' sh "$case/suite/verify.sh" "$case/libraries" "$case/new" --package one
    [ ! -e "$case/new" ]
}
malformed_reports() {
    recorded
    report "$own, $linked"
    size=$(wc -c < "$case/report")
    cp "$case/report" "$case/good"
    # Cut in the last line, between its goals and in its counters
    for less in 2 3 30 200 $((size - 60)); do
        head -c $((size - less)) "$case/good" > "$case/report"
        refused 'isn'\''t a JSON object'
    done
    while IFS="$tab" read -r edit message; do
        report "$own, $linked" "$edit"
        refused "$message"
    done <<EOF
s/"open": 0/"open": 0, "open": 0/${tab}isn't a JSON object
s/"replayed": true/"replayed": true, "replayed": true/${tab}isn't a JSON object
s/}, {/} {/${tab}isn't a JSON object
s/}, {/}, , {/${tab}isn't a JSON object
s/}],/},],/${tab}isn't a JSON object
s/"total": 2/"total": 1 1/${tab}isn't a JSON object
s/"total": 2/"total": "2"/${tab}driver_proofs refused the input.
s/"total": 2, //${tab}driver_proofs refused the input.
s/"kind": "proof-coverage"/"kind": "proof"/${tab}Missing report
s/"goal_digest": "digest", //${tab}driver_proofs refused the input.
s/{"kind": "status"}/[]/${tab}isn't a JSON object
EOF
}
# The digest writes other characters as Python's json.dumps does.
digest_of_other_characters() {
    recorded 's/, "dependencies": "[^"]*"//; s/"expected": "[^"]*"/"expected": "'"$(
        # A tab, a quote, a backslash, DEL, e with acute, U+20AC, U+1F600
        printf '[["main::\\t\\"\\\\\\u007f\\u00e9\\u20ac\\ud83d\\ude00","\\n\\r\\b\\f\\u0001/",true,null,null]]' | digest
    )"'"/; s/"total": 2/"total": 1/'
    id=$(printf 'main::\\\\t\\\\"\\\\\\\\\177\303\251\342\202\254\360\237\230\200')
    report "$own" "s|main::f#s0.bounds.1|$id|; s|\"goal_digest\": \"digest\"|\"goal_digest\": \"\\\\n\\\\r\\\\b\\\\f\\\\u0001\\\\/\"|; s|_profile\": \"makoto-linear.4\"|_profile\": null|"
    accepted 1
}
incomplete_known_answers() {
    rows=
    i=0
    while [ "$i" -lt 11 ]; do
        rows="$rows{\"op\": 1, \"input\": \"00\", \"expected\": \"0aff\"}, "
        i=$((i + 1))
    done
    printf '[%s{"op": 2, "input": "00", "expected": "0a"}]\n' "$rows" > "$case/answers"
    kem() {
        rm -rf "$case/cases"
        mkdir "$case/cases"
        "$TOOL" records ml_kem/conformance "$case/cases" "$@"
    }
    kem "$case/answers" > "$case/table"
    [ "$(wc -l < "$case/table")" -eq 16 ]
    printf '\2\0' | cmp - "$case/cases/13.in"
    message="The known answers are incomplete or a case can't be written."
    refusal "$message" kem
    refusal "$message" kem "$case/answers" "$case/answers"
    refusal "$message" kem "$case/missing"
    # The cases of the last run are still there.
    kem "$case/answers" > "$case/table"
    refusal "$message" "$TOOL" records ml_kem/conformance "$case/cases" "$case/answers"
    for edit in 's/{[^}]*}, //' 's/"op": 2/"op": 256/' 's/"0a"/"0a0"/' 's/"0a"/"0x0g"/' 's/, "expected": "0a"//' 's/]$//'; do
        sed "$edit" "$case/answers" > "$case/changed"
        refusal "$message" kem "$case/changed"
    done
    rm -rf "$case/cases"
    mkdir "$case/cases"
    refusal "$message" "$TOOL" records blst/conformance "$case/cases" "$case/answers"
    refusal "$message" "$TOOL" records other/conformance "$case/cases"
}
recorded_totals() {
    "$TOOL" libraries "$inventory" > "$case/libraries"
    [ "$(wc -l < "$case/libraries")" -eq 70 ]
    "$TOOL" drivers "$inventory" > "$case/drivers"
    # 105 different open goals, counted for each driver
    [ "$(sed 1d "$here/original-open.csv" | cut -d , -f 1,2 | sort -u | wc -l)" -eq 105 ]
    [ "$(sed 1d "$here/original-open.csv" | wc -l)" -eq 105 ]
    head -n 1 "$here/original-open.csv" | grep -q '^program,prior_open_id,'
    awk -v replay="$here/replay.csv" -v open="$here/original-open.csv" '
        function fail(why) { print "  " name ": " why; bad = 1 }
        BEGIN {
            while ((getline line < open) > 0) { split(line, f, ","); count[f[1]]++ }
            getline line < replay
            columns = split(line, f, ",")
            for (i = 1; i <= columns; i++) at[f[i]] = i
            while ((getline line < replay) > 0) {
                split(line, f, ",")
                name = f[at["program"]]
                if (name in row) fail("twice in replay.csv")
                row[name] = line
                rows++
                replayed += f[at["replayed"]]
                matched += f[at["matched_dependency_goals"]]
            }
        }
        {
            name = $1
            if (!(name in row)) { fail("not in replay.csv"); next }
            split(row[name], f, ",")
            if ($5 != count[name] + 0) fail("prior open goals")
            if ($4 != f[at["prior_goals"]]) fail("prior goals")
            if ($2 != f[at["replayed"]]) fail("replayed goals")
            if ($3 != f[at["package_profile"]]) fail("profile")
            if (($6 == "-" ? "" : $6) != f[at["prior_load_error"]]) fail("load error")
            if (($7 != "-") != ($4 > 0)) fail("linked goals")
            if (f[at["open"]] != "0") fail("open goals")
            if (length($8) != 64 || $8 ~ /[^0-9a-f]/) fail("digest of the goals")
            if (length($9) != 71 || $9 !~ /^sha256:/ || substr($9, 8) ~ /[^0-9a-f]/) fail("source tree")
        }
        END {
            name = "all"
            if (NR != 33 || rows != NR) fail("drivers")
            if (replayed != 467209 || matched != 424377) fail("sums")
            exit bad
        }' "$case/drivers"
}
patches_match_scope() {
    "$TOOL" libraries "$inventory" > "$case/libraries"
    "$TOOL" drivers "$inventory" > "$case/drivers"
    sums=$(awk '{ open += $5; goals += $4; if ($6 != "-") errors = errors " " $6 }
        END { print NR, open, goals errors }' "$case/drivers")
    [ "$sums" = '33 105 425318 U0006 E0701' ]
    for patch in "$here"/patches/*.patch; do basename "$patch" .patch; done | sort > "$case/patched"
    sed 's|/.*||' "$case/drivers" | sort -u | cmp - "$case/patched"
    : > "$case/seen"
    while read -r name; do
        patch=$here/patches/$name.patch
        [ "$(awk -v name="$name" '$1 == name { print $4 }' "$case/libraries")" = "$(digest < "$patch")" ]
        sed -n 's|^--- a/||p' "$patch" > "$case/old"
        sed -n 's|^+++ b/||p' "$patch" > "$case/new"
        [ -s "$case/old" ]
        cmp "$case/old" "$case/new"
        while read -r file; do
            case $file in
                */Kamotsu.toml) driver=$name/${file%/Kamotsu.toml} ;;
                */src/main.mkt) driver=$name/${file%/src/main.mkt} ;;
                *) echo "  $patch changes $file" >&2; return 1 ;;
            esac
            line=$(awk -v name="$driver" '$1 == name' "$case/drivers")
            [ -n "$line" ]
            case $file in
                */Kamotsu.toml) [ "$(printf '%s\n' "$line" | cut -d ' ' -f 6)" != - ] ;;
            esac
            echo "$driver" >> "$case/seen"
        done < "$case/old"
    done < "$case/patched"
    sort -u "$case/seen" > "$case/changed"
    cut -d ' ' -f 1 "$case/drivers" | sort | cmp - "$case/changed"
}

all='
    replay_and_reordered_goals missing_reference incomplete_driver_report bad_inventory
    changed_or_missing_goals copy_rejects_drift_and_preserves_inputs
    updated_export_needs_no_second_patch old_export_needs_its_patch git_pin_must_include_the_fix
    missing_or_unexpected_sources survey_assembly wrong_use inventory_uses_catalogue_revisions
    library_only_reports_are_checked full_survey survey_refuses_drift prover_protocol
    malformed_reports digest_of_other_characters incomplete_known_answers recorded_totals
    patches_match_scope
'
# shellcheck disable=SC2086
[ "$#" -gt 0 ] || set -- $all
for name do
    # shellcheck disable=SC2086
    printf '%s\n' $all | grep -Fqx -e "$name" || fail "$name is not one of the tests."
done
tests=0
failed=0
for name do
    case=$work/$name
    mkdir "$case"
    # In a condition the shell would ignore set -e.
    set +e
    (set -e; "$name")
    result=$?
    set -e
    tests=$((tests + 1))
    if [ "$result" -eq 0 ]; then echo "$name ok"; else echo "$name FAILED"; failed=$((failed + 1)); fi
done
echo "$tests tests, $failed failed"
[ "$failed" -eq 0 ]
