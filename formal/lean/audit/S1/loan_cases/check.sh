#!/bin/sh
# The expected source digests and row measurements are from the original
# independent emitters. This focused test needs no signed release archive.
set -eu
export LC_ALL=C
case $# in
    0) live=no;;
    1) [ "$1" = --rust ] || exit 2; live=yes;;
    *) echo 'Usage: sh loan_cases/check.sh [--rust]' >&2;exit 2;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "${S1_LOAN_DRIVER:-}" ]; then
    sh "$here/build.sh" "$tmp"
    S1_LOAN_DRIVER=$tmp/target/debug/s1_loan_cases
fi
case $S1_LOAN_DRIVER in /*) exe=$S1_LOAN_DRIVER;; *) exe=$PWD/$S1_LOAN_DRIVER;; esac
cd "$tmp"
reject() {
    if "$exe" "$@" > output 2> error || [ -s output ]; then
        echo "Accepted altered input $*" >&2
        exit 1
    fi
    grep -q 'invalid loan counter' error
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
# The published three traces have the same input byte schedule. The
# interpreter emits different cost fields for each of the three programs.
for kind in counter nested canonical; do
    jq -cn --arg kind "$kind" '
      [range(511) as $j |
       (if $j < 256 then $j else $j-255 end) as $x |
       [range(28)|($x+89*.)%256] as $before |
       (if $j>=256 then [10,$x,43,6]
        elif $kind=="counter" then [9,$x,47+49*$x,6+8*$x]
        elif $x==0 then [9,0,88,10]
        elif $kind=="nested" then [9,$x,47+96*$x,6+13*$x]
        else [9,$x,42+139*$x,5+17*$x] end) +
       [$before,(if $j<256 then $x else $x-1 end),
        ($before | .[14]=.[13] | .[21]=.[13] | .[16]=8 | .[22]=8 | .[20]=9 | .[27]=9)]]' > "$kind.rust"
    jq -c '.[]|[.[0],.[1],.[5]]+.[4]+.[6]' "$kind.rust" > "$kind.rows"
done

jq -cn '{goals:[range(8) |
    {binders:["n","ok"],carriers:["Int","Bool"],id:tostring,class:"assert",
     hyps:[["and",["var",1],["truth",true]]],claim:["le",["int","-8"],["var",0]]}]}' > scalar
jq -cn '{goals:([range(16)|null]+[range(8) |
    {binders:["n","p","enabled"],carriers:["Int",["list",["named","main","Pair"]],"Bool"],
     id:("count#"+tostring),class:"assert",statement:"True",
     hyps:[["eq",["app","len",[["var",1]]],["int","2"]],["bool",false]],
     claim:["le",["int","-8"],["add",["var",0],["int","1"]]]}])}' > inventory

for kind in counter nested canonical; do
    "$exe" trace "$kind.rust" > profile
    "$exe" compare "$kind.rust" "$kind.rows" > stats
    case $kind in
        counter) matches stats d4eacd543d899dff1e85c8b31b9a59b65f66386ba40336f194b6d1c2ae7822b3;;
        nested) matches stats 02e815408cad3f11c099fba7c8602a5ee878515c1c9cc0ad122d52497b80085c;;
        canonical) matches stats 0789a7ad8c83c383e1b164ae9d014aad831147cb9bb58ac61921b6ce458bf823;;
    esac
    jq -cS 'del(.lean,.comparisons,.bytes_written)' stats > expected
    cmp expected profile
    [ "$("$exe" controls "$kind.rust" "$kind.rows")" = 9 ]
    head -c 1000 "$kind.rust" > bad
    reject trace bad
    sed '256d' "$kind.rows" > bad
    reject compare "$kind.rust" bad
done
for column in 0 1 2 3 30 31 44 45 58; do
    jq -c --argjson j "$column" 'if input_line_number==256 then .[$j]+=1 else . end' counter.rows > bad
    reject compare counter.rust bad
done
echo 'Matched all 511 records for three interpreter profiles and rejected changed fields.'

for mode in direct control; do
    "$exe" "$mode" "$here/$mode.json" "$here/Audit.lean.in" > audit
    case $mode in
        direct) matches audit b2fe27ee3a000fde3ef10075c8004fd3f188d7573fab99bbf167792523d341d5;;
        control) matches audit a5409e58e5543e11e91c2d68ea86fff29b459c3368113724c6cccd23b7866486;;
    esac
    for edit in 'del(.modules[0])' 'del(.targets[0])' '.targets[0]=.targets[1]' '.modules[0]="Name!"'; do
        jq -c "$edit" "$here/$mode.json" > bad
        reject "$mode" bad "$here/Audit.lean.in"
    done
done
"$exe" claims inventory scalar "$here/Claims.lean.in" > claims
matches claims 8b494e52df4821e096175a0f300b50f74a981a401ee860632106b5ac80753bb8
"$exe" literal inventory "$here/Literal.lean.in" "$here/Item.lean.in" > literal
matches literal 07b102bbe3f87061e0b4656101b0bee242e6faf870e6f6d5a08f0ae1d74d749d
for edit in 'del(.goals[17])' '.goals[16].binders=[]' '.goals[16].carriers[1]=["x"]' \
        '.goals[16].claim=["var",1]' '.goals[16].claim=["var",14]' '.goals[16].hyps[0]=["var",-1]' \
        '.goals[16].claim=["int","-0"]' '.goals[16].claim=["int","001"]' '.goals[16].claim=["unknown"]'; do
    jq -c "$edit" inventory > bad
    reject literal bad "$here/Literal.lean.in" "$here/Item.lean.in"
    reject claims bad scalar "$here/Claims.lean.in"
done
echo 'Matched both assumption audits, eight scalar claims and eight literal proofs.'

# Prefix transport, concrete Core bytes and the closing receipt dependency check.
jq '.goals=.goals[:16]' inventory > borrower
"$exe" goals inventory scalar "$here/Claims.lean.in" borrower > groups
cmp claims groups
for edit in 'del(.goals[0])' '.goals[15]={id:"changed"}'; do
    jq "$edit" borrower > bad
    reject goals inventory scalar "$here/Claims.lean.in" bad
done
jq -n '[range(3) | "A does not depend on any axioms","B depends on axioms: [propext, Classical.choice, Quot.sound]"]' > lines
test "$("$exe" claims_log lines)" = ok
for edit in 'del(.[0])' '.[3]="X depends on axioms: [sorryAx]"' '.[2]="unexpected"'; do
    jq "$edit" lines > bad
    reject claims_log bad
done
printf '%s' '{"name":"abc","list":[null, false, true, 99999999999999999999, [], {}]}' > core
"$exe" sample core "$here/Nested.lean.in" > sample
matches sample f04c2746fc8d91d5c4a0b16288172352299a8e4d6db6446aa641da1b603cc4e7
for invalid in '-1' '100000000000000000000' '0.5' '"\n"' '"\u00ff"' '{"x":0,"x":1}'; do
    printf '%s' "$invalid" > bad
    reject tree bad
done
"$exe" nested "$here/nested.json" "$here/Audit.lean.in" > audit
matches audit aa13f56e333df5ba04d31f7153e262a0262aafb1759c33156d5e970f7cf99aff
"$exe" final "$here/final.json" "$here/Audit.lean.in" "$here/Final.lean.in" > audit
matches audit b6e84afa6f645ba95facc10d8909b9f1f7633fe6be1ce85788e66ee6986950fc
"$exe" changed "$here/Changed.lean.in" > changed
matches changed 24f5a49709f069a941da2cdc58f17c4e5eb2856df636baaade83114a6fa1dd4c
for edit in 'del(.need[3])' 'del(.exclude[0])' '.targets[1]=.targets[0]'; do
    jq "$edit" "$here/final.json" > bad
    reject final bad "$here/Audit.lean.in" "$here/Final.lean.in"
done

plan=$here/canonical.json
"$exe" canonical "$plan" "$here/Audit.lean.in" > audit
matches audit 51747b97392ec87680d0af742a4219911f90d3d188b8a9c4e07f883aac00bb3e
"$exe" walk "$plan" "$here/GroupedWalk.lean.in" > walk
matches walk 8700d291e1859adbfdd6575fc6c9eaed031da7404be814d1d31a02690acc1e38
for edit in 'del(.dependencies[0].need[2])' 'del(.dependencies[0].exclude[4])'; do
    jq "$edit" "$plan" > bad
    reject walk bad "$here/GroupedWalk.lean.in"
done
jq -nc '{goals:[range(29)|{statement:"x > 0",binders:["x"],hyps:["x"]}]}' > grouped
printf d > defs
"$exe" grouped grouped grouped defs defs "$here/GroupedClaims.lean.in" > text
matches text 7af0f9e8ba1953bf85c3dd398b51b32a7218935fe40407bedf146ab9e827f1c0
for edit in 'del(.goals[-1])' '.goals[15].statement="changed"'; do
    jq "$edit" grouped > bad
    reject grouped bad grouped defs defs "$here/GroupedClaims.lean.in"
done
reject grouped grouped grouped defs text "$here/GroupedClaims.lean.in"

for stage in direct control nested final canonical; do
    plan=$here/$stage.json
    jq '(.modules|map({key:.,value:[]})|from_entries) as $logs |
        {inputs:{M:"test"},trusted:0} + (if .grouped then
            {logs:$logs,assumptions:["Audited 74"],dependencies:["Verified 33 required dependencies."],
             comparison:{comparisons:511},mutations:9}
        elif .main then
            {reports:$logs,axioms:["Audited 5"],comparison:{comparisons:511},mutations:9}
        else {logs:$logs,checks:["Audited 4"],refused:[1,16,17,24]} end)' "$plan" > report
    jq '{inputs,comparison,mutations}' report > expected
    test "$("$exe" counter_record "$plan" expected report)" = ok
    if [ "$stage" = canonical ]; then
        jq '.dependencies=["wrong"]' report > bad
        reject counter_record "$plan" expected bad
    fi
    reject counter_archive "$plan" expected report
    jq --arg pin "$(shasum -a 256 report | cut -d' ' -f1)" '.pin=$pin' "$plan" > local
    test "$("$exe" counter_archive local expected report)" = ok
    for edit in '.inputs.M="changed"' 'del(.axioms,.checks,.assumptions)' 'del(.reports,.logs)' \
              '.refused=[]|.mutations=0' '.refused[0]=2|.comparison.comparisons=510'; do
        jq "$edit" report > bad
        reject counter_record "$plan" expected bad
    done
done
echo 'Matched the nested Core sample, closing audit and four rejected proof texts.'
. "$here/binding_checks.sh"
(mkdir receipts && cd receipts && . "$here/receipt_checks.sh")
(mkdir active && cd active && . "$here/support_checks.sh")
(mkdir resumed && cd resumed && . "$here/resume_checks.sh")
(mkdir cold && cd cold && . "$here/cold_checks.sh")
(mkdir semantic && cd semantic && . "$here/semantic_checks.sh")

# These digests use the previous assumption and dependency printers.
for stage in frames rules recognize; do
    plan=$here/$stage.json
    "$exe" "$stage" "$plan" "$here/Audit.lean.in" > audit
    case $stage in
        frames)
            matches audit aefe12cacf6b5b28f48a7b048f7af3c91611061b09e75d0938af6a5f4fbf6563 ;;
        rules)
            matches audit 089f3be52e6251c9c6271016cf9f8401b8bb5bef3ad9cb71fcc20994d3cd11fa
            "$exe" walk "$plan" "$here/rules.lean.in" > walk
            matches walk 20c643e44404535a953ab0f363d5e7264837bc5aa081b43ac78265b0e9cd974d ;;
        recognize)
            matches audit 7894e467e1423b10a8fb5111c3327dedcdce7cefcd684c88bf140202f5e48a73
            "$exe" walk "$plan" "$here/recognize.lean.in" > walk
            matches walk 0bff36f8590eed1e4f7c0e5066a8cdd600938d8975937d7e7333ed7c90aa359e ;;
    esac
    jq 'del(.targets[0])' "$plan" > changed
    reject "$stage" changed "$here/Audit.lean.in"

    # Rehearse archive comparison with a local digest. The published
    # digest must still reject these simulated records.
    jq '{inputs:{imports:{"M":"test"}},assumptions:["Audited 6 theorem declarations."],reports:{}}
       + (if .vm then {dependencies:[.dependencies[]|"Verified test dependencies"],vm:.vm}
          else {} end)' "$plan" > report
    jq '.inputs' report > expected
    test "$("$exe" record "$plan" expected report)" = ok
    reject archive "$plan" expected report
    jq --arg pin "$(shasum -a 256 report | cut -d' ' -f1)" '.pin=$pin' "$plan" > local
    test "$("$exe" archive local expected report)" = ok
    jq '.imports.M="changed"' expected > changed
    reject archive local changed report
    jq '.assumptions=[]' report > changed
    reject record "$plan" expected changed
    if [ "$stage" != frames ]; then
        jq '.dependencies[0].need[1]=.dependencies[0].need[0]' "$plan" > changed
        reject walk changed "$here/$stage.lean.in"
        jq 'del(.vm[0])' report > changed
        reject record "$plan" expected changed
        jq 'del(.dependencies[0])' report > changed
        reject record "$plan" expected changed
    fi
done
echo 'Matched the three grouped counter audits and both dependency walks.'

# Independently count each branch at each caller position. The matrices
# in the emitted Lean definitions are signed integer lists.
set -- "$here/Caller.lean.in" "$here/Rows.lean.in" "$here/Invoice.lean.in"
"$exe" rows "$here/rows.json" "$@" > modules.json
matches modules.json 77f8849fbf442062c5364268836927cb1dbad645e2adeb9f11b5ef18d91874ec
jq -e --slurpfile config "$here/rows.json" '
    [.LoanCallerRows | split("\n")[] | select(startswith("def rows_")) |
     split(" := ")[1] | fromjson] as $rows |
    def counts($positions):
        [$positions[] | $rows[.][]] |
        [length, ([.[][] | length] | length), ([.[][] | length] | add)] ;
    length == 29 and ($rows|length) == 17 and
    counts($config[0].nested) == [13,402,6922] and
    counts($config[0].grouped) == [16,547,10503]
' modules.json > /dev/null
for edit in '.rules[1].name="unknown"' '.rules[2]=.rules[1]' '.rules[1].direct=""' \
        '.rules[6].hyps=0' 'del(.rules[0])' 'del(.grouped[1])' '.nested[0]=17'; do
    jq "$edit" "$here/rows.json" > bad
    reject rows bad "$@"
done
echo 'Matched 29 caller modules with 949 signed rows across 20 applications.'

for n in 27 29; do
    jq -cn --argjson n "$n" '{goals:[range($n) | {id:("f\""+tostring),statement:"True"}]}' > published
    "$exe" "published$n" published "$here/Published.lean.in" > claims
    case $n in
        27) matches claims 3bccd40aaa42ee061129fc990facfb39fee3de477c95f7997031043fd450781a ;;
        29) matches claims caf705c18d75272995d5b4edb8a19ff5e1e9656a15a5886e935b2d1676164086 ;;
    esac
    for edit in 'del(.goals[0])' '.goals += [.goals[0]]' 'del(.goals[17].id)' 'del(.goals[2].statement)'; do
        jq "$edit" published > bad
        reject "published$n" bad "$here/Published.lean.in"
    done
    jq '.goals[16].statement="False"' published > bad
    "$exe" "published$n" bad "$here/Published.lean.in" > edited
    grep -Fq '{False}' edited
done
# The second loop sits inside a conditional else block. The driver
# changes exactly one annotation (or copies the earlier site).
jq -nc '
    def head($site; $local; $body):
        {site:$site,kind:{While:{
            invariants:[{origin:"Inline",prop:{kind:{Binary:["Eq",{kind:{Binary:["Add",1,2]}}]}}}],
            decreases:[{ty:"MathInt",kind:{Lift:{kind:{Local:$local}}}}],body:$body}}};
    {fns:([range(9)|null]+[{body:[head(3;2;[
        {kind:{If:{then_block:[],else_block:[head(9;0;[])]}}}])]}])}' | tr -d '\n' > annotated
"$exe" loop_edits annotated > edited
matches edited 83d96dd47ed1fd9edf7944709861b390b5ffe2d2668d0c217653b06bc384aeda
for edit in 's/"site":9/"site":3/' 's/"body":\[\]/"body":{}/' \
            's/"Add"/"Sub"/' 's/"Inline"/"Intrinsic"/' 's/"Local":2/"Local":0/' \
            's/"If"/"Break"/' 's/"site":3/"site": 3/'; do
    sed "$edit" annotated | tr -d '\n' > bad
    reject loop_edits bad
done
for stage in loops combined step caller borrower main issuance; do
    plan=$here/$stage.json
    scan=$here/Receipt.lean.in
    if [ "$stage" = issuance ]; then scan=$here/IssuanceWalk.lean.in; fi
    "$exe" "$stage" "$plan" "$here/Audit.lean.in" > audit
    "$exe" walk "$plan" "$scan" > walk
    case $stage in
        issuance)
            matches audit 6cea3b316f7913c3d037f5498110a8f940eb9f7a376ee71497b9b8ace968be80
            matches walk d91b8c7f39f482661a87809ff796f76909bdbba31016dfe6b5d1487560f38225 ;;
        loops)
            matches audit 6a1e8af140abfce1f5b6dd33e35660d78e5c958ff1e0aa498c16cbe0f026113c
            matches walk 4e8692487aa9449ae0c7094bb8b8c1826fc89b16e301ed6382983632cfc1656f ;;
        combined)
            matches audit cd8f11ffec8dd83ce70fd81cb2a92ef52418a71a70bd482a25d76debf25943b2
            matches walk f600b80d8bb75c7219bca63d11d34b00ac0bec5a29cdd66445b648d1f458a120 ;;
        step)
            matches audit c303357eb155a08a4c83c57e2bc5868d3648253d624703ad1392472cf3c73c47
            matches walk b0cf344ab8c224524c9fdd77eec98c9c7146b3c5306e1d971153db3a4eb23043 ;;
        caller)
            matches audit d7e67405a9e99e184e96c32d5406d8e8364aaf9eb58c6c86e3f7f85e0526fe9e
            matches walk ae78f04e927523d58b102f5cc00a1aed89630c60b74695eb9698766c4f20a777 ;;
        borrower)
            matches audit 94e94201f6525d1ce695b806f3c6fb5428edea15f7c8609da3eaf87242a999a1
            matches walk 414d343bbc3e3946ceea0c3ab4fbc84fd85bb2afcf931f8600de63ad43f72c9a ;;
        main)
            matches audit 663d3e1c957e0eea7cf124c4528c3820875e67179f99be0e829529c9d272a5e2
            matches walk 0279cf138b897da68e830b4799bab5e96e901bf99864a550d5b48c73ac78fda8 ;;
    esac
    for edit in 'del(.modules[0])' '.root="Unknown"' '.targets[1]=.targets[0]'; do
        jq "$edit" "$plan" > bad
        reject "$stage" bad "$here/Audit.lean.in"
    done
    for edit in 'del(.dependencies[0])' 'del(.dependencies[0].exclude[0])' \
             '.dependencies[0].need[0]=.dependencies[0].need[1]'; do
        jq "$edit" "$plan" > bad
        reject walk bad "$scan"
    done
    jq '{inputs:{proof:{"M":"sample"}},reports:(.modules|map({key:.,value:[]})|from_entries),
         assumptions:["Audited proof."],dependencies:[.dependencies[] | "Verified dependencies"],vm:.vm}' \
         "$plan" > report
    jq '.inputs' report > expected
    test "$("$exe" record "$plan" expected report)" = ok
    reject archive "$plan" expected report
    jq --arg pin "$(shasum -a 256 report | cut -d' ' -f1)" '.pin=$pin' "$plan" > local
    test "$("$exe" archive local expected report)" = ok
    for edit in 'del(.vm[0])' 'del(.dependencies[0])' '.dependencies[0]="wrong"' \
        '.assumptions=[]' '.reports.extra=[]' '.reports |= (del(.[keys[0]]) + {extra:[]})'; do
        jq "$edit" report > bad
        reject record "$plan" expected bad
    done
done
echo 'Matched seven receipt audits and 21 dependency roots and rejected altered reports.'

for stage in vacancy inner order frame; do
    plan=$here/$stage.json
    case $stage in
        vacancy|inner) template=$here/Stack.lean.in ;;
        order|frame) template=$here/Order.lean.in ;;
    esac
    "$exe" "$stage" "$plan" "$here/Audit.lean.in" "$template" > audit
    case $stage in
        vacancy) matches audit f83676c22a5e80968e13482aa1b3bb4f48ca2f6b26b7791ab3136b31145d5b89 ;;
        inner) matches audit 0b057b4f4602917d22a798572e56ad8c78b3abe77267082f34071eaf38f716c0 ;;
        order) matches audit 47c5c4391c9c73dd2f80cefe646ab68167a29d2aa0e5460c5dc5580847d94854 ;;
        frame) matches audit afc78a38525f901d8a1e428a4b1b4482c04dd76a27444b1b4ef94f168af7e3d7 ;;
    esac
    for edit in 'del(.modules[0])' 'del(.roots[0])' '.need[1]=.need[0]' '.targets[0]="invalid!"'; do
        jq "$edit" "$plan" > bad
        reject "$stage" bad "$here/Audit.lean.in" "$template"
    done
    jq '(.modules|map({key:.,value:[]})|from_entries) as $logs |
        {inputs:{prior:{M:"test"}},assumptions:["Audited 7 theorem declarations."]} +
        (if .exercise then {vm:.vm,replay:$logs} else {reports:$logs} end)' "$plan" > report
    jq '.inputs' report > expected
    test "$("$exe" record "$plan" expected report)" = ok
    reject archive "$plan" expected report
    jq --arg pin "$(shasum -a 256 report | cut -d' ' -f1)" '.pin=$pin' "$plan" > local
    test "$("$exe" archive local expected report)" = ok
    for edit in '.inputs.prior.M="changed"' '.assumptions=[]' 'del(.replay,.reports)'; do
        jq "$edit" report > bad
        reject record "$plan" expected bad
    done
    if [ "$stage" = vacancy ] || [ "$stage" = inner ]; then
        jq 'del(.exclude[0])' "$plan" > bad
        reject "$stage" bad "$here/Audit.lean.in" "$template"
        for edit in '.assumptions[0]="Audited wrong"' '.vm[1]="changed"' '.replay |= (.[keys[0]]=["changed"])'; do
            jq "$edit" report > bad
            reject record "$plan" expected bad
        done
    fi
done
echo 'Matched suspension, inner-call, writeback schedule and frame audits.'

for stage in open_core open_loans open_boxes agreement open_combined; do
    plan=$here/$stage.json
    "$exe" "$stage" "$plan" "$here/Audit.lean.in" > audit
    "$exe" walk "$plan" "$here/Receipt.lean.in" > scan
    "$exe" verdicts "$plan" > vm
    printf '\n' >> vm
    case $stage in
        open_core)
            matches audit 4fd80128107ac53f9188b992763780e1db6bee54534311e54b1b6db4ee4ff28b
            matches scan 3f14f43ae5aac95cf93759d28a02476d185a723fd4b10ca79a42ade5b07c5e71
            matches vm fe039b67ebdaa5b64d803bd8dad0993e3172bfdcc1385408d6ca8980606c65d7;;
        open_loans)
            matches audit 5a69f41c014e9833d73a4e62ee035fb8539cf694cb0160c46fe31a64622c7c02
            matches scan 1faa0567565ee23a9355a40f2febc9b0a4f757ce45de237b4b6d0746ef15c646
            matches vm 85facbbb0f75fe43cca35b1e04b03bdfb72f0859bb5dea3d48992924ff753cb0;;
        open_boxes)
            matches audit a1e8c839bfaf98d4c3f6c75474ac1926335e11ebbddfcc52ee18a2be160ff979
            matches scan 1773b04c2bcfe847f108e1b09afd73ab40beb53cf5129cf86a453a4ca1c54f6f
            matches vm 8b800455df630c0d53868060b26dd8317ffeddf4c34c54b55e94276d085c6aac;;
        agreement)
            matches audit 132a7d8a4c66c5b3b74afae32a9af27174b2d382cec0a95b8c3b1fc1d9f7e983
            matches scan d91f7ac1e056f82a26e0cb31c004dfca971f0490f0c187eb3d4989edaacc30dc
            matches vm 8b800455df630c0d53868060b26dd8317ffeddf4c34c54b55e94276d085c6aac;;
        open_combined)
            matches audit 0ccdc7b6c9ed13a96dda19f07c34c361620cdf497ba1d13ef976ad30cd65ef87
            matches scan 2c024ed091e36c89048c518647124ffee5e75a0d4efee813c1311cf49971d16a
            matches vm 9dfe6ab34749dbcea237357a7f74c7a26ff9b084813b86fa2cdfe5d508b8f881;;
    esac
    for edit in 'del(.modules[0])' '.endpoints[0]="Bad"' '.targets[1]=.targets[0]'; do
        jq "$edit" "$plan" > bad
        reject "$stage" bad "$here/Audit.lean.in"
    done
    for edit in 'del(.dependencies[0])' 'del(.dependencies[0].need[0])' '.endpoints[0]="Bad"' \
                '.dependencies[1].exclude[0]="invalid!"'; do
        jq "$edit" "$plan" > bad
        reject walk bad "$here/Receipt.lean.in"
    done
    jq '.cases[.cases|keys[0]]+=1' "$plan" > bad
    reject verdicts bad
    jq --slurpfile vm vm '{
        inputs:{proof:"example"},assumptions:["Audited 20 theorem declarations."],
        dependencies:[.dependencies[]|"Verified dependency."],vm:$vm[0],
        reports:((.modules+.linear)|map({key:.,value:[]})|from_entries)}' "$plan" > report
    jq '.inputs' report > expected
    test "$("$exe" record "$plan" expected report)" = ok
    reject archive "$plan" expected report
    jq --arg pin "$(shasum -a 256 report | cut -d' ' -f1)" '.pin=$pin' "$plan" > local
    test "$("$exe" archive local expected report)" = ok
    for edit in '.inputs.proof="changed"' '.assumptions=[]' 'del(.dependencies[0])' \
        '.vm[.vm|keys[0]]=["changed"]' 'del(.reports[.reports|keys[0]])'; do
        jq "$edit" report > bad
        reject record "$plan" expected bad
    done
done
for stage in aggregate counter counter_goals unified; do
    plan=$here/$stage.json
    "$exe" "$stage" "$plan" "$here/Audit.lean.in" > audit
    "$exe" walk "$plan" "$here/Receipt.lean.in" > scan
    case $stage in
        aggregate)
            matches audit bcf0c68627e2ad3384f4d5b0cf1313eb4a2554a6f045af109433ee308d165968
            matches scan 2be0d61b178b0c456471e40b8318cea568002aae0f0376562a9dd0820b37261d ;;
        counter)
            matches audit a762503ae9dc298c3058e4e70bb9d016d2399792679d385cc7e76d8f9034a75f
            matches scan 4fb122638ca9057c648c7268755f85c445bc9f945e376a8e574c4c910081d845 ;;
        counter_goals)
            matches audit 3109c0c3d12834c3bd1488e132290260310b0d9d7441dc4bf36489d124c874e9
            matches scan 2c70d0462ef35ea68abce54307fa5757df73526fb08451ea558ea04f24df2bf8 ;;
        unified)
            matches audit b60904e218e039ff00ca0c86272545b23babced065e6254b0e377978b9cdfea2
            matches scan 11a78c09c47c11d670d68e9efe455d7539acb6674ee38e7934c72277d3d4a9f1 ;;
    esac
    for edit in 'del(.modules[0])' '.targets[1]=.targets[0]' '.endpoints[0]="Bad"'; do
        jq "$edit" "$plan" >bad
        reject "$stage" bad "$here/Audit.lean.in"
    done
    for edit in 'del(.dependencies[0])' 'del(.dependencies[0].need[0])' '.dependencies[0].exclude[0]="!"'; do
        jq "$edit" "$plan" >bad
        reject walk bad "$here/Receipt.lean.in"
    done
done
echo 'Matched OpenCore, four ownership audits, 33 dependency walks and their VM controls.'
echo 'Matched four mixed proof audits and all 17 dependency walks.'

# The host lists files. The native executable reads and digests them.
plan=$here/census.json
jq 'def digit: . as $i | "0123456789abcdef"[$i:$i+1];
    del(.pin,.controls) | to_entries | map(.key as $kind | .value |=
    (to_entries|map([.key,($kind+"/"+.key),[range(.value)|("0"*62+(. / 16|floor|digit)+(.%16|digit))]])))|from_entries' \
    "$plan" > files
jq -r 'to_entries[]|.key as $kind|.value[]|[$kind,.[0],.[1],(.[2]|length)]|@tsv' files |
while read -r family name dir count; do
    mkdir -p "$dir/arith.evidence"
    printf '%s%s' "$family" "$name" > "$dir/core.json"
    printf '%s%smanifest' "$family" "$name" > "$dir/arith.ofuda"
    i=0
    while [ "$i" -lt "$count" ]; do
        printf '%s%s%s' "$family" "$name" "$i" > "$dir/arith.evidence/$(printf '%064x' "$i")"
        i=$((i+1))
    done
done
"$exe" census "$plan" files > rows
matches rows 6b293934c09fdfdd4c0ae5c5c23412ac35b38cc7c1efe3ef29130953a5f0a654
for edit in 'del(.dispatch[0])' 'del(.fixtures[0][2][0])' '.fixtures[0]=.fixtures[1]' \
            '.dispatch[0][2][0]=.dispatch[0][2][1]' '.dispatch[0][2][0]="../core.json"'; do
    jq "$edit" files > bad
    reject census "$plan" bad
done
printf 'controls\n' > controls
jq --arg pin "$(shasum -a 256 rows | cut -d' ' -f1)" --arg log "$(shasum -a 256 controls | cut -d' ' -f1)" \
    '.pin=$pin|.controls=$log' "$plan" > local
test "$("$exe" census_archive local rows rows controls)" = ok
test "$("$exe" census_record local rows rows controls)" = ok
reject census_archive "$plan" rows rows controls
reject census_archive local rows rows files
printf x >> dispatch/combined/core.json
"$exe" census "$plan" files > changed
reject census_record local rows changed controls
echo 'Matched 11 census packages and 121 evidence files. Rejected changed files and controls.'

# Rebuild the independent Rust harnesses on request. Select only library
# artifacts from this one Cargo build in a disposable target directory.
if [ "$live" = yes ]; then
    root=$(CDPATH='' cd "$here/../../../../.." && pwd)
    (cd "$root" && CARGO_PROFILE_DEV_DEBUG=0 cargo build --locked --offline --jobs 2 \
        --target-dir "$tmp/cargo" --message-format=json -p makoto-front -p makoto-interp \
        -p ukehi -p makoto-validate) > cargo.jsonl
    for tool in production loan_counter; do
        set -- rustc --edition=2021 -L "dependency=$tmp/cargo/debug/deps" "$here/../$tool.rs" -o "$tmp/$tool"
        for name in makoto_core makoto_front makoto_validate makoto_interp serde_json ukehi; do
            file=$(jq -ser --arg name "$name" '
                [.[] | select(.reason=="compiler-artifact" and .target.name==$name)
                 | .filenames[] | select(endswith(".rlib"))] | last // error("missing " + $name)
            ' cargo.jsonl)
            set -- "$@" --extern "$name=$file"
        done
        "$@"
    done
    for pair in LoanCounter:counter LoanNested:nested LoanCanonical:canonical; do
        name=${pair%:*}
        kind=${pair#*:}
        mkdir "$name"
        cp "$here/../$name.mkt" "$name/main.mkt"
        : > "$name/main.spec.mkt"
        ./production "$name" "$name" --aggregate
        ./loan_counter "$name/core.json" > observed
        cmp observed "$kind.rust"
        "$exe" compare observed "$kind.rows" > stats
    done
    "$exe" literal LoanCounter/inventory.json "$here/Literal.lean.in" "$here/Item.lean.in" > real
    matches real cfefc0462d7cf3bf2e1997fb2716d9a8764821841fdb860de180d9a73b1bc54b
    "$exe" claims LoanCounter/inventory.json scalar "$here/Claims.lean.in" > real
    test "$(head -1 real)" = '85 31'
    tail -n +2 real > combined
    matches combined 7f2cd0b3386ae6f37fcf8f47205476f8d4cf15ff1439107f0fa13e24911e8e88
    "$exe" sample LoanNested/core.json "$here/Nested.lean.in" > real
    matches real 114d41be1c0c68daf227c30cb65a1049dfea38185b35167cb42c223bcd942c8d
    "$exe" sample LoanCanonical/core.json "$here/Canonical.lean.in" > real
    matches real 7ec818a5866ab0f9a9d5dc087f70a36270bb19bfe4ec6b389aa62b8cf1431d36
    "$exe" literal_suffix LoanNested/inventory.json "$here/ReceiptClaims.lean.in" > real
    matches real 1b4bf000de8a19f6c1ed83df8f13975676fa58f1d8459fe89b15f88d33328d18
    "$exe" grouped LoanCanonical/inventory.json LoanNested/inventory.json \
        LoanCanonical/definitions.txt LoanNested/definitions.txt "$here/GroupedClaims.lean.in" > real
    matches real 6cbebb0a281c9ed11ab4012104a0c73dfa747886bf967be9b3013b7b01a6db41
    "$exe" loop_edits LoanNested/core.json > real
    matches real 826acf308ed2d62afebab688b2ee0caea9fa24c46990fc88996e6160e844ce90
    "$exe" loop_edits LoanCanonical/core.json > real
    matches real e6a21a9d1ab56fa7d99703eadbd59f365fd6ef460aa52bd1aab59a5cde6a1421
    "$exe" published27 LoanNested/inventory.json "$here/Published.lean.in" > real
    matches real 3713e8e86d4162bc11d454b5a9ddce7e95319e85d65d46d55209ee8062a16912
    "$exe" published29 LoanCanonical/inventory.json "$here/Published.lean.in" > real
    matches real 7720da8ca0f1dec7b8c3113838d032595de9c6f2a8e0b963d5d2f02ec5e81325
    echo 'Matched three fresh Rust traces and proof sources for the 24-, 27- and 29-goal inventories.'
fi
