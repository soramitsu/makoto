def parts($token):
    split($token) | if length == 2 then . else error("expected one " + $token) end;
parts("pub fn labels(") as [$prefix,$rest] |
($rest | parts("pub fn both(")[1]) as $candidate |
($candidate | parts("fn learnfold(")[0]) as $decoder |
if $candidate | contains("return 65535u64") then
    $prefix + "pub fn labels(" + ($decoder | parts("learnfold(") | join("totals("))
        + "pub fn both(" + $candidate
else error("expected saturating fold") end
