for n in 27 29; do
    jq -cn --argjson n "$n" --slurpfile plan "$here/support.json" '
        [range(1;$n+1) as $i |
         if $i<=16 then {}
         else (if $n==27 or $i<=23 then $i elif $i==24 then 23 elif $i==25 then 22 else $i-2 end) as $role |
         $plan[0].roles[$role-17] as $rule |
         ($rule.origin // [[0]]) as $rows |
         {goal:{binders:[["a","Int"],["b","Bool"]],hyps:[range(48)|"a > 0"]},
          branches:[$rows[]|[["1","0","1"]]+[.[]|if $rule.direct then ["-1","0","0"] else ["0","1","0"] end]],
          weights:[$rows[]|[0]+[.[]|1]]} end]' > "sample$n"
done
for n in 27 29; do
    "$exe" "support$n" "$here/support.json" "sample$n" "$here/Active.lean.in" "$here/Justify.lean.in" > active
    if [ "$n" = 27 ]; then
        matches active ab8ddc2e5a817fe83cf51f71049af6e2f2227150295ffd104dc8e0e15a5bd6ed
    else
        matches active ef21dc9ab4f9fdcd2c477ab61a63a1dacf105a99e38c7a7fdbd6eb10a053204b
    fi
    for edit in 'del(.[-1])' 'del(.[16].branches[0])' '.[16].weights[0][1]=0' \
                '.[16].branches[0][1][2]="1"' '.[17].branches[0][1][0]="0"' \
                '.[17].weights[0][1]=2' '.[16].goal.hyps=[]'; do
        jq "$edit" "sample$n" > bad
        reject "support$n" "$here/support.json" bad "$here/Active.lean.in" "$here/Justify.lean.in"
    done
done
plan=$here/sparse.json
"$exe" sparse "$plan" "$here/Audit.lean.in" > audit
matches audit c74821776dc883a548977acf17acb37627fc3c0295237597efc12c05b9db50af
"$exe" walk "$plan" "$here/SparseWalk.lean.in" > sweeps
jq -jr '.[0]' sweeps > first
jq -jr '.[1]' sweeps > second
matches first 19ac012f7469a264315ffec3656e9bac8711a98a0463b280453fdf53da3f4bd7
matches second c246d1711c08cc9af68f430f7c056830825ec6aa97440a43de140fcce1da1318
for edit in 'del(.dependencies[1])' 'del(.dependencies[0].need[1])'; do
    jq "$edit" "$plan" > bad
    reject walk bad "$here/SparseWalk.lean.in"
done
jq '{inputs:{proof:{"M":"sample"}},reports:(.modules|map({key:.,value:[]})|from_entries),
     axioms:["Audited proof."],closure:["Visited 1","Visited 2"]}' "$plan" > report
jq '.inputs' report > expected
test "$("$exe" record "$plan" expected report)" = ok
for edit in '.inputs.bad=0' '.axioms=[]' 'del(.reports.LoanNestedPackage)' 'del(.closure[0])' '.closure[0]="wrong"'; do
    jq "$edit" report > bad
    reject record "$plan" expected bad
done
echo 'Matched 24 active-row proofs and both sparse scans. Rejected changed rows, claims and weights.'
