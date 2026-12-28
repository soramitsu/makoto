# Generated package manifests and task edits captured independently from
# the four box and vector samples and the compiler-observed worker cases.
while read -r name expected; do
    "$driver" manifest "$name" > "$tmp/manifest"
    [ "$(digest "$tmp/manifest")" = "$expected" ]
done <<'CASES'
box b45ecc8cec67bfe8056e00f6d7a017311824f268404c2c845699e429ff5f305a
boxmixed ada5f7118cb7418842192c302f219ffb901e0db35f2398085e28da16311ff3a8
mixedreserve 84672e31f69995c0365aaeeb8843b94510da8f4de6e51212ffeb812532bef7db
heapchecks 65ae149983dadf69f045ebad41a58e771727b0312bceae34800e0f8473cee959
CASES
reject "$driver" manifest unknown
while read -r name expected; do
    "$driver" edit "$name" task/main.mkt > "$tmp/edited"
    [ "$(digest "$tmp/edited")" = "$expected" ]
    if [ "$name" != Worker ]; then reject "$driver" edit "$name" "$tmp/edited"; fi
done <<'CASES'
Worker 0f93e4ad47f0e4d805c3f6cfc3a55ff6efea93d57e1e797d3b050e5b0875d27b
Detached 4439c9ec06d7636720fa4cf4ba8a9ef0aaa6289f9f3e1705d9827271c33ba105
Wrong 098b4bb76937c6f014cb16be1f80fc518978fc86e1efcf755c2904137e69d1ce
Fallback 22e88c30ea6e1340c245777f0f8eec0893d2dff9d8b47632322acd9202ef4b28
CASES
reject "$driver" worker Worker "$tmp/echo.json" "$tmp/echo.ukehi"
"$driver" printer stats_consumer > "$tmp/printer"
[ "$(digest "$tmp/printer")" = ed2a55438269a1578b04654dc6f396b62fc67a1b221fc6f7e8477777917e7a57 ]

# Preserve the difference between one valid prefix and a complete body.
cat > "$tmp/stems" <<'CASES'
input mask divrem search transfer codec fill ledger octet pair workspace gate files echo crypto tls
archive mask divrem search transfer codec fill ledger sha2 norito
CASES
jq -cn '{package:"echo", fns:([range(0;18) | {body:null}] +
  [{name:{module:"echo",name:"records_keep_sent_below_received"},body:[]}])}' > "$tmp/pair"
tag=$({ printf 'makoto.core.v1\000'; cat "$tmp/pair"; } | shasum -a 256 | cut -d ' ' -f 1)
jq -Rn --arg tag "sha256:$tag" '{packages:[inputs | split(" ") | .[0] as $label |
    .[1:][] | {group:$label,name:.,core:$tag,bodies:1}]}' < "$tmp/stems" > "$tmp/report"
"$driver" saved "$tmp/report" > "$tmp/saved"
[ "$(wc -l < "$tmp/saved")" -eq 24 ]
for edit in 'del(.packages[0])' '.packages[0]=.packages[1]' '.packages[1].name="invented"'; do
    jq "$edit" "$tmp/report" > "$tmp/change"
    reject "$driver" saved "$tmp/change"
done
cat > "$tmp/body" <<'JSON'
{"name":"echo","bodies":[{"id":18,"name":"echo::records_keep_sent_below_received","callee":15,
  "call":0,"bind":1,"remaining":9,"valid":true,"read":false,"generated":false}]}
JSON
set -- "$driver" compare input-echo "$tmp/pair"
[ "$("$@" "$tmp/body" "$tmp/report")" = 1 ]
for edit in '.bodies[0].read=true' '.bodies[0].generated=true' '.bodies[0].callee=16' \
    '.bodies[0].id=19' '.bodies[0].valid=false' '.bodies[0].extra=true' 'del(.bodies[0])'; do
    jq "$edit" "$tmp/body" > "$tmp/change"
    reject "$@" "$tmp/change" "$tmp/report"
done
jq '.bodies[0].valid=false' "$tmp/body" > "$tmp/refused"
for label in order post; do
    [ "$("$driver" compare "control-$label" "$tmp/pair" "$tmp/refused" "$tmp/report")" = 1 ]
    reject "$driver" compare "control-$label" "$tmp/pair" "$tmp/body" "$tmp/report"
done
echo 'Checked generated manifests, worker edits, saved inventory and Echo prefix controls.'
