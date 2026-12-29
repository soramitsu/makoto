#!/bin/sh
# Compare exact coverage, refusal controls and, when supplied, the five
# inventories produced by the S1 Rust observer with --statements.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case $# in
    0) source_dir=;;
    2) [ "$1" = --observed ] || exit 2; source_dir=$2;;
    *) echo "usage: sh claims/check.sh [--observed DIR]" >&2; exit 2;;
esac
if [ -n "${S1_CLAIMS_DRIVER:-}" ]; then driver=$S1_CLAIMS_DRIVER
else
    sh "$here/build.sh" "$tmp"
    driver=$tmp/target/debug/s1_claims
fi
plans=$here/plans.json
reject() {
    if "$driver" "$1" "$2" "$plans" > "$tmp/unexpected" 2> "$tmp/error"; then
        echo "accepted changed $1 input" >&2
        exit 1
    fi
    test ! -s "$tmp/unexpected"
    grep -q '^invalid S1 claim inventory' "$tmp/error"
}

# The comparison mode belongs to the supplied rows. Missing information,
# an explicitly false mode and a stale comparison have different outcomes.
jq -n '{core:"core",matched_ids:["call"],declaration_ids:["example"],refused:{},accepted:false} as $row
       | {name:"echo",compared:$row,report:{packages:{echo:$row},declarations:true,host_questions:false}}' \
       > "$tmp/comparison"
for mode in true false null; do
    jq --argjson m "$mode" 'if $m==null then .report=null else .report.host_questions=$m end' \
        "$tmp/comparison" > "$tmp/current"
    "$driver" comparison "$tmp/current" > "$tmp/observed"
    test "$(cat "$tmp/observed")" = "$mode"
done
for change in '.compared.core="other"' '.compared.matched_ids=["read"]' '.compared.declaration_ids=[]' \
              '.compared.refused={"call":1}' '.compared.accepted=true' 'del(.report.host_questions)' \
              '.report.host_questions=1' '.report.declarations=false' 'del(.compared.core)' \
              'del(.report.packages.echo)' '.report.declarations=1'; do
    jq "$change" "$tmp/comparison" > "$tmp/changed"
    reject comparison "$tmp/changed"
done
echo "Checked comparison modes and 11 stale or incomplete reports."

# Every ID must have a direct proof, even when the general generator
# matched that body or declaration. Preserve the original order.
cat > "$tmp/account" <<'JSON'
{"rows":[{"id":"call","goal":"digest-call"},{"id":"example","goal":"digest-example"},
         {"id":"read","goal":"digest-read"}],
 "matched_ids":["call"],"declaration_ids":["example"],"direct":["read","call","example"]}
JSON
"$driver" account "$tmp/account" > "$tmp/accounted"
jq -e 'map(.id)==["call","example","read"] and map(.direct)==[true,true,true] and
       map(.general)==[true,true,false] and map(.goal)==["digest-call","digest-example","digest-read"]' \
       "$tmp/accounted" >/dev/null
for edit in '.direct=[]' '.direct=["call","example"]' '.direct=["read","example"]' \
    '.direct=["read","call"]' '.direct=["read","call","write"]' '.direct+=["write"]' \
    '.rows|= .+.' '.matched_ids+=["example"]' '.matched_ids+=["write"]' '.direct+=["read"]'; do
    jq "$edit" "$tmp/account" > "$tmp/changed"
    reject account "$tmp/changed"
done
echo "Checked coverage order, overlap and 10 omission, replacement and duplicate controls."

# Synthetic statements exercise binder recovery, counter selection and
# TLS module boundaries independently of the release archives.
for mode in stats tls; do
    jq -cn --slurpfile plan "$plans" --arg mode "$mode" '
        {rows:[$plan[0][$mode].sites[][0] | split("#") as $s |
          {id:., item:$s[0], class:($s[1]|split(".")[1]),
           kind:(if $s[0]|contains("@example") then "example" else "function" end),
           raw:"∀ (x : Int) (y : Int),\n  (h1 : x < y) →\n  (h2 : y > 0) →\n  True"}]}' > "$tmp/$mode"
    "$driver" "$mode" "$tmp/$mode" "$plans" > "$tmp/plan"
    jq -e '(.generated|to_entries|.[0].value|contains("  intro x y h1 h2\n")) and
           (.ids|length)==(if .generated.StatsReleased then 21 else 119 end)' "$tmp/plan" > /dev/null
    for edit in 'del(.rows[0])' '.rows|=reverse' '.rows[0].kind="example"' '.rows[0].id="wrong"'; do
        jq "$edit" "$tmp/$mode" > "$tmp/changed"
        reject "$mode" "$tmp/changed"
    done
done
jq -e '(.generated|length)==8 and (.targets|length)==129 and
       (.generated.TlsReleased1 | contains("rw [h2]\n  exact status h1"))' "$tmp/plan" >/dev/null
jq '.rows[0].class="wrong"' "$tmp/tls" > "$tmp/changed"
reject tls "$tmp/changed"
jq -cn --slurpfile plan "$plans" '{rows:[$plan[0].echo.counts[] | . as $pair | range(0;.[1]) |
    {id:($pair[0]+"#s"+tostring),item:$pair[0],kind:"function",raw:"∀ (x : Int), True"}]}' > "$tmp/echo"
"$driver" echo "$tmp/echo" "$plans" > "$tmp/plan"
jq -e '(.ids|length)==53 and (.targets|length)==55' "$tmp/plan" > /dev/null
jq '.rows[0].item="main::main"' "$tmp/echo" > "$tmp/changed"
reject echo "$tmp/changed"
jq -cn --slurpfile plan "$plans" '{core:$plan[0].crypto.core,
    rows:[range(0;43)|{id:("goal"+tostring), item:"main::sign",kind:"function",class:"bounds",
      raw:"∀ (x : Int), True"}]}' > "$tmp/crypto"
"$driver" crypto "$tmp/crypto" "$plans" > "$tmp/plan"
jq -e '(.ids|length)==43 and (.targets|length)==48' "$tmp/plan" > /dev/null
for edit in '.core="different"' '.rows[0]=.rows[1]'; do
    jq "$edit" "$tmp/crypto" > "$tmp/changed"
    reject crypto "$tmp/changed"
done
echo "Checked Stats, Echo, Crypto and TLS theorem generation and input refusals."
# The supplemental planner must remove exactly those obligations
# already proved in the other modules. A direct row table has its own mode.
jq -cn '{package:"gate",prior:["main::draw#x"],rows:(
    [{item:"main::draw",id:"main::draw#x"}] +
    [range(6) | {item:"selection::accepts",id:("selection::accepts#"+tostring),kind:"function",raw:"True"}])}' \
    > "$tmp/gate"
"$driver" values "$tmp/gate" "$plans" > "$tmp/full"
jq -e '(.ids|length)==6 and .targets[5]=="claim5" and (.source | contains("  intros; subst_vars; simp"))' \
    "$tmp/full" >/dev/null
for edit in '.prior=[]' '.prior+=["missing"]' '.prior+=.prior' '.package="other"' '.rows|=reverse|del(.rows[0])' \
            '.rows[2]=.rows[1]' '.rows[3].item="other"' '.suffix=".Frame"'; do
    jq "$edit" "$tmp/gate" > "$tmp/changed"
    reject values "$tmp/changed"
done
# The FILES controls consume the literal statement type from the plan.
# These small cases can run even without the observed Windows services.
jq -cn '{statements:[range(16) | [("item"+tostring), ("T"+tostring)]],
    audit_tail:"tail"}' > "$tmp/literal"
printf 'theorem q : T0 := by\n  trivial\n' > "$tmp/proof"
"$driver" files-weaken "$tmp/literal" "$tmp/proof" 0 > "$tmp/altered"
grep -qx 'theorem q : T0 ∧ False := by' "$tmp/altered"
"$driver" files-field "$tmp/literal" ids > "$tmp/ids"
jq -e '. == [range(16) | "item"+tostring]' "$tmp/ids" >/dev/null
test "$("$driver" files-field "$tmp/literal" audit)" = tail
printf '{"rules":2,"goals":[1,2]}' > "$tmp/rows"
"$driver" files-change "$tmp/rows" order > "$tmp/changed"
jq -e '. == {rules:2,goals:[2,1]}' "$tmp/changed" >/dev/null
"$driver" files-input "$tmp/proof" "$tmp/rows" "$tmp/literal" "$tmp/proof" "$tmp/proof" "$tmp/proof" \
    > "$tmp/request"
jq -e '.core==.source and .observed.rules==2 and (.ofuda.statements|length)==16' "$tmp/request" >/dev/null
bad_files() {
    code=0
    "$driver" "$@" > "$tmp/unexpected" 2> "$tmp/error" || code=$?
    test "$code" = 1
    test ! -s "$tmp/unexpected"
    grep -q '^invalid S1 claim inventory' "$tmp/error"
}
cat "$tmp/proof" "$tmp/proof" > "$tmp/twice"
bad_files files-weaken "$tmp/literal" "$tmp/twice" 0
for index in 00 1 16; do bad_files files-weaken "$tmp/literal" "$tmp/proof" "$index"; done
bad_files files-field "$tmp/literal" base
bad_files files-field "$tmp/rows" ids
bad_files files-change "$tmp/rows" short
bad_files files-change "$tmp/rows" unknown
echo "Checked FILES replay inputs and eight malformed controls."

# Stage a job without a Windows installation. The proof order differs
# from lexical order, so any accidental sorting changes the audit inputs.
mkdir "$tmp/job"
printf '{"definitions":"def a := 1\\n"}' >"$tmp/exact"
printf '{"support":["Base"],"generated":{"Z":"z","A":"a"},"roots":["Z","A"],"extra":[],"ids":["x"],"targets":["T.x"]}' >"$tmp/job.plan"
"$driver" job-stage "$tmp/job.plan" "$tmp/job" direct "$tmp/exact" >"$tmp/job.ids"
test "$(cat "$tmp/job/modules")" = 'Base Z A'
test "$(cat "$tmp/job/roots")" = 'Z A'
test "$(cat "$tmp/job/Z.lean")" = z
test "$(cat "$tmp/job/Defs.lean")" = 'def a := 1'
test "$(cat "$tmp/job.ids")" = '["x"]'
bad_files job-stage "$tmp/job.plan" "$tmp/job" direct "$tmp/exact"
mkdir "$tmp/rejected"
jq '.generated={"../escaped":"body"}' "$tmp/job.plan" >"$tmp/malformed"
bad_files job-stage "$tmp/malformed" "$tmp/rejected" direct "$tmp/exact"
test ! -e "$tmp/escaped.lean"
printf '["y"]' >"$tmp/more"
test "$("$driver" job-combine "$tmp/job.ids" "$tmp/more")" = '["x","y"]'
bad_files job-combine "$tmp/job.ids" "$tmp/literal"
"$driver" printer "$here/../data_goal.rs" >"$tmp/printer"
grep -q '^fn carrier(' "$tmp/printer"
cat "$here/../data_goal.rs" "$here/../data_goal.rs" >"$tmp/two"
bad_files printer "$tmp/two"

coverage=$tmp/coverage
mkdir "$coverage"
for n in gate files echo crypto tls; do
    jq -cn --arg n "$n" '{name:$n,core:"c",goals:[{id:$n,goal:"h"}]}' >"$coverage/$n.ukehi"
    printf '{"core":"c","base":"b","toolchain":{"build":"v"},"codegen":{"target":"t"}}' >"$coverage/$n.ofuda"
    jq -cn --arg n "$n" '{core:"c",matched_ids:(if $n=="echo" then [] else [$n] end),
         declaration_ids:[],accepted:false,refused:{}}' >"$coverage/$n.cmp"
    printf '["%s"]' "$n" >"$coverage/$n.ids"
done
printf 'null' >"$tmp/unreported"
"$driver" coverage "$tmp/unreported" "$coverage" "$tmp/inventory" >"$tmp/summary"
grep -Fxq 'Supplied comparison 4/5. Direct proofs 5/5, covering 1 generator omissions.' "$tmp/summary"
jq -e '.host_questions==null and .compiler==["t","v"] and
    (.packages|keys_unsorted)==["gate","files","echo","crypto","tls"] and
    (.packages.echo|keys_unsorted)==["core","base","questions","refused","accepted"] and
    (.packages.echo.questions[0]|keys_unsorted)==["id","goal","general","direct"] and
    .packages.echo.questions[0].general==false and .packages.echo.questions[0].direct' "$tmp/inventory" >/dev/null
bad_files coverage "$tmp/unreported" "$coverage" "$tmp/inventory"
printf '["echo","echo"]' >"$coverage/echo.ids"
bad_files coverage "$tmp/unreported" "$coverage" "$tmp/invalid"
printf '["echo"]' >"$coverage/echo.ids"
jq '.toolchain.build="other"' "$coverage/gate.ofuda" >"$coverage/tls.ofuda"
bad_files coverage "$tmp/unreported" "$coverage" "$tmp/invalid"
test ! -e "$tmp/invalid"
echo 'Checked proof staging, printer boundaries, ordered coverage, duplicate IDs and mixed compiler refusal.'

[ -n "$source_dir" ] || exit 0

# These hashes cover complete generated declarations, targets, support
# modules and root lists from the earlier independent implementation.
while read -r mode expected; do
    name=$mode
    if [ "$mode" = stats ]; then name="echo"; fi
    if [ "$mode" = files ]; then
        jq -cn --rawfile core "$source_dir/files.json" --slurpfile obs "$source_dir/files.ukehi" \
            --rawfile prelude "$here/../../../Makoto/Prelude.lean" --rawfile v2 "$here/../../../Makoto/V2.lean" \
            --rawfile source "$here/../FilesReleased.lean" --slurpfile plan "$plans" \
            '{core:$core,observed:$obs[0],prelude:$prelude,v2:$v2,source:$source,
              ofuda:{base:$plan[0].files.base,obligations:[$obs[0].goals[]|{axioms:[],depends_on:[]}]}}' > "$tmp/payload"
        for edit in '.core+=" "' '.ofuda.base="wrong"' '.ofuda.obligations[0].depends_on=["extra"]' \
            '.observed.goals|=reverse' '.prelude+=" "' '.v2+=" "' '.source=""'; do
            jq "$edit" "$tmp/payload" > "$tmp/changed"
            reject files "$tmp/changed"
        done
    else
        jq -cn --slurpfile obs "$source_dir/$name.ukehi" --slurpfile exact "$source_dir/$name.statements" \
            '$obs[0].goals as $rows | $exact[0].claims as $claims |
             if ($rows|length)!=($claims|length) then error("incomplete statements") else
             {core:$obs[0].core, rows:[range(0;$rows|length)|$rows[.] + {raw:$claims[.]}]} end' > "$tmp/payload"
    fi
    "$driver" "$mode" "$tmp/payload" "$plans" > "$tmp/plan"
    jq -cS . "$tmp/plan" > "$tmp/ordered"
    [ "$(shasum -a 256 "$tmp/ordered" | cut -d ' ' -f 1)" = "$expected" ] || {
        echo "changed $mode declarations or audit inventory" >&2
        exit 1
    }
    cp "$tmp/plan" "$tmp/$mode.checked"
    echo "Matched $mode source and audit inventory."
done < "$here/goldens.txt"

# These reference digests include all original theorem texts, 20 decimal
# proofs and the ordered targets. Prior IDs come from the checked plans.
for name in gate echo; do
    jq -cn --slurpfile obs "$source_dir/$name.ukehi" --slurpfile exact "$source_dir/$name.statements" \
       --arg name "$name" --slurpfile stats "$tmp/stats.checked" --slurpfile echo "$tmp/echo.checked" '
       $obs[0].goals as $rows | $exact[0].claims as $claims |
       if ($rows|length)!=($claims|length) then error("incomplete statements") else
       {package:$name,rows:[range(0;$rows|length)|$rows[.] + {raw:$claims[.]}],
        prior:(if $name=="gate" then [$rows[]|select(.item=="main::draw")|.id]
               else $stats[0].ids+$echo[0].ids end)} end' > "$tmp/$name.request"
    "$driver" values "$tmp/$name.request" "$plans" > "$tmp/proofs"
    jq -cS . "$tmp/proofs" > "$tmp/$name.values"
done
jq '.rows |= map(if .item=="main::parses_ports" then .raw="True" else . end)' \
    "$tmp/echo.request" > "$tmp/changed"
reject values "$tmp/changed"
while read -r owner suffix target; do
    jq --arg owner "$owner" --arg suffix "$suffix" \
        '{package:"echo",suffix:(if $suffix=="-" then "" else $suffix end),rows:[.rows[]|select(.item==$owner)]}' \
        "$tmp/echo.request" > "$tmp/direct"
    "$driver" value_rows "$tmp/direct" "$plans" > "$tmp/direct.plan"
    jq -j .source "$tmp/direct.plan" > "$tmp/$target"
done <<'ROWS'
echo::parse_port - Parse.lean
main::shift .Shift Shift.lean
lines::frame .Frame Frame.lean
ROWS
(cd "$tmp" && shasum -a 256 -c -) <<'DIGESTS'
91b411a411ac35595efc0470eef7ffe156eeef97dd5446f0ce73104624669b1f  gate.values
37f934ffd3df44f896848ab7c5c1ecbb16f70cd4057faa3851b6acc930c2fb19  echo.values
7425289e040b7606427321e32b6d81d9017bc7f5cb9ea418bd502ebbea37505b  Parse.lean
6e2765b6252662af733e48dcee814936f3c669d177b640d5c777b399f0cc6175  Shift.lean
ce06ce56585109826343eb9e763f5edbf57bf64680113a79a8c680b9f3ef210a  Frame.lean
DIGESTS
