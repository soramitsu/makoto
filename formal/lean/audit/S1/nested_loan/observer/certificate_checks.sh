# Sourced by check.sh. Compare the independent printer's output, including
# the matrix signs, u64 spelling, both slice profiles and four run groups.
t=$here/templates
jq -c --rawfile Header "$t/certHeader.lean.in" --rawfile Index "$t/certIndex.lean.in" \
    --rawfile Receipt "$t/certReceipt.lean.in" --rawfile Run "$t/certRun.lean.in" \
    --rawfile Signed "$t/certSigned.lean.in" \
    '.templates={Header:$Header,Index:$Index,Receipt:$Receipt,Run:$Run,Signed:$Signed}' \
    "$here/certificates.json" > "$tmp/cert-plan"
set -- "$tmp/cert-plan"
"$driver" cert audit "$1" "$1" > "$tmp/audit"
jq -rj .audit "$tmp/audit" > "$tmp/audit.lean"
test "$(shasum -a 256 "$tmp/audit.lean" | cut -d ' ' -f 1)" = \
    160cf1072f6475b4e504ed3d8ca3a64e9a98417d17b23aee6895017556c3a6c8

jq -cn '{group:0,projected:"[]",rows:[range(1;17)|
    {cert:{translation:"direct",weights:[[1]],prepared:(.==9 or .==10)},
     matrices:[[[-1,0,9]]],calls:[{cells:[1,1,0],weights:[1],columns:3}]}]}' > "$tmp/matrix"
sed 's/-1,0,9/-1,0,18446744073709551615/g' "$tmp/matrix" > "$tmp/large"
"$driver" cert signed "$1" "$tmp/large" > "$tmp/signed.lean"
test "$(shasum -a 256 "$tmp/signed.lean" | cut -d ' ' -f 1)" = \
    88fe24d60962514f60955a65828f57fe52cbe50dc29fa1c99b221328ecc90fad
for group in 0 1 2 3; do
    jq -c --argjson group "$group" '.group=$group' "$tmp/matrix" > "$tmp/group"
    "$driver" cert runs "$1" "$tmp/group"
done > "$tmp/run.lean"
test "$(shasum -a 256 "$tmp/run.lean" | cut -d ' ' -f 1)" = \
    63dcf7170bc15b39c2434dac303e0b63c5bf2e1ea26c9e8d209157ee850cc013
jq -c 'del(.rows[8].calls[0].weights)' "$tmp/matrix" > "$tmp/bad"
reject "$driver" cert signed "$1" "$tmp/bad"
jq -c '.rows[0].cert.translation="changed"' "$tmp/matrix" > "$tmp/bad"
reject "$driver" cert runs "$1" "$tmp/bad"

jq -cn '("sha256:"+"0"*64) as $tag |
    {index:5,base:$tag,rows:[range(1;17)|(.==9 or .==10) as $slice |
      {goal:{digest:$tag,id:("id"+tostring),statement:"True"},
       cert:{profile:(if $slice then "makoto-linear/4-field-slice/1" else "makoto-linear/4" end)},
       data:("7b2270726f66696c65223a226d616b6f746f2d6c696e6561722f34"+
             (if $slice then "2d6669656c642d736c6963652f31" else "" end)+"227d")}]}' > "$tmp/index"
"$driver" cert index "$1" "$tmp/index" > "$tmp/index.lean"
test "$(shasum -a 256 "$tmp/index.lean" | cut -d ' ' -f 1)" = \
    ea9c4e37d8cfd530c84fcb00231665bb077c006b26b384d47a4d56c26c921583
for edit in '.index=6' 'del(.rows[1])' '.rows[7].data+="20"' '.rows[10].goal.digest="sha256:x"'; do
    jq -c "$edit" "$tmp/index" > "$tmp/bad"
    reject "$driver" cert index "$1" "$tmp/bad"
done
echo "Matched four witness groups, signed matrices, sixteen receipt proofs and 393 conclusions."
