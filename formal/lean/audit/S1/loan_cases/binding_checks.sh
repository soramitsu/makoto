# Run from the disposable directory set up by check.sh.
for stage in binding flow; do
    plan=$here/$stage.json
    "$exe" "$stage" "$plan" "$here/Audit.lean.in" > audit
    if [ "$stage" = binding ]; then
        matches audit 5bf73c35504d6f39b9f31c2a5879eef7d17cb404161fe9f9c5406ecd52e30d18
    else
        matches audit ed85a2897d38dfacb157ee5b1d2976722ef8249307e2cbf1267aa5cb4671fed3
    fi
    for edit in 'del(.modules[1])' '.targets[0]=.targets[1]' '.targets[0]="bad!"'; do
        jq "$edit" "$plan" > bad
        reject "$stage" bad "$here/Audit.lean.in"
    done
    jq '(.modules|map({key:.,value:"file"})|from_entries) as $files |
       {assumptions:["Audited 5 theorem declarations."],logs:($files|map_values([]))} +
       (if .altered then {inputs:{new:$files},refused:.altered} else {inputs:{extra:$files}} end)' "$plan" > report
    jq '.inputs' report > expected
    test "$("$exe" record "$plan" expected report)" = ok
    reject archive "$plan" expected report
    jq --arg pin "$(shasum -a 256 report | cut -d' ' -f1)" '.pin=$pin' "$plan" > local
    test "$("$exe" archive local expected report)" = ok
    for edit in '.inputs.bad=0' '.assumptions=[]' 'del(.logs[.logs|keys[0]])'; do
        jq "$edit" report > bad
        reject record "$plan" expected bad
    done
    if [ "$stage" = binding ]; then
        jq '.refused[0]=27' report > bad
        reject record "$plan" expected bad
    fi
done
plan=$here/binding.json
"$exe" altered "$plan" "$here/../LoanNestedFinal.lean" > changed
matches changed 70eb098b069591ef062d8749e04da61590689635d813430eaf161ab7d6a5ec7a
jq '.altered[2]=1' "$plan" > bad
reject altered bad "$here/../LoanNestedFinal.lean"

jq --rawfile bounds "$here/../LoanRebaseBound.lean" '
  def base:
    "import LoanRebase\nimport LoanRebaseTags0\nimport LoanRebaseChain\nnamespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined\n";
  {modules:[.modules[4:-1][]|sub("LoanNested";"LoanRebase") as $key |
      [$key,(if $key=="LoanRebaseLedger" then base+"def tree : J := receive msg\n"
             elif $key=="LoanRebaseBound" then $bounds
             elif ($key|test("Goal1[89]$")) then ($key[-2:]) as $i |
                  base+"theorem hashGoal"+$i+" : test\ntheorem checkedGoal"+$i+" : test\n"
             else base end)]],
   split:["first cut\n","second cut\n"],goals:27,obligations:27}' "$plan" > fragments
reader=$here/../LoanRebase.lean
"$exe" bind "$plan" fragments "$reader" > sources
matches sources 1835df3d8681a25792a746bbb1c477a3007f757f7166d201101a9040540e50e7
for edit in '.goals=26' '.obligations=25' '.split[0]=""' '.modules[2]=.modules[0]' \
            '.modules[7][1]="no hash lemma"' 'del(.modules[-2])'; do
    jq "$edit" fragments > bad
    reject bind "$plan" bad "$reader"
done
sed 's/rows.length = 24/rows.length = 25/' "$reader" > bad
reject bind "$plan" fragments bad
echo 'Matched the 20 binding modules, two audits and six altered claims.'
