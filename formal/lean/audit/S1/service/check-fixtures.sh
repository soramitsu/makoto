# Generated package manifests and task edits captured independently from
# the heap samples and the compiler-observed worker cases.
while read -r name expected; do
    "$driver" manifest "$name" > "$tmp/manifest"
    [ "$(digest "$tmp/manifest")" = "$expected" ]
done <<'CASES'
box b45ecc8cec67bfe8056e00f6d7a017311824f268404c2c845699e429ff5f305a
boxmixed ada5f7118cb7418842192c302f219ffb901e0db35f2398085e28da16311ff3a8
mixedreserve 84672e31f69995c0365aaeeb8843b94510da8f4de6e51212ffeb812532bef7db
heapchecks 65ae149983dadf69f045ebad41a58e771727b0312bceae34800e0f8473cee959
callchain f9d6c32cc1d5781c387c392adc45b98b68845fa51ba9662e1fc5ccc1f9b2b490
vchain 5902be1fe33b8784bd4c7b05f98c6642f3322a9312a3e2fe9334b30dc094949f
contractbox 398625e03dcd3e84e603b7fb943067117599e4e5655cd3baf32de3cf0418e442
deepchain 03b3672cd3444e2ffc6701e18ac54ab66fdbaf68fb0f3e4b2d038f416fd13921
forkbox 104c1e19fa2a19a61a9d5e7f0301e24177b83bc6610fc7db637c01b70bc3d109
earlybox a8ad006e06bc463b2164997fd7e2dc6537bdc917e6b8e7267ae48c8e09ae2251
loopbox aee5164df6353fe5064c4484684d1b99fe6967d1c17ed4718636c9348433734d
countbox 2b0c8f2bbc18a39f42c3c35f6eeca98d734c4af7d90b6c4fa014af2db623b04c
recurbox 79ff30284cb84ad0679c0b8bf18acbf9ccb65d003241f14633c5a1332b1c3647
partition c72a95f62091e3e5e98e2fc2db19da5aeb7ba4c83791dc9cb8dc9207a86520e8
loanbox 96a2ce4a668bf23c43187f71740d1c66f2b81c2b7ea20c7c817da4f8ec20e54f
sharecall f56cde6aff5570b56d932648b17fedb044305e8654304f3f8412e415e86f34b2
aliascall 54f29547c8311d7b65beff10b7e8863e379f34dfd3fe918c583afc68e19e2f93
handoff f6969ed24f1549ca96a84c16577044d59ffcb42bc27644db2a51d9278557354e
delegated 214b94d456d109995cbc3958ed72b8175c4c9a3416953d55871feb4495943227
sharedheap 45f49509e7b58f6222675d49f7ca749d30805848b3a9b264298c487a7d5f10bd
CASES
reject "$driver" manifest unknown
"$driver" edit Crossed HostHeapAcrossLoan.mkt > "$tmp/crossed"
[ "$(digest "$tmp/crossed")" = 6772140c3add91e7706a623e42eade0fb9713cc6d21fe205275ab77cb0816283 ]
reject "$driver" edit Crossed "$tmp/crossed"
while read -r name expected; do
    "$driver" edit "$name" task/main.mkt > "$tmp/edited"
    [ "$(digest "$tmp/edited")" = "$expected" ]
    if [ "$name" != Worker ]; then reject "$driver" edit "$name" "$tmp/edited"; fi
done <<'CASES'
Worker 0f93e4ad47f0e4d805c3f6cfc3a55ff6efea93d57e1e797d3b050e5b0875d27b
Detached 4439c9ec06d7636720fa4cf4ba8a9ef0aaa6289f9f3e1705d9827271c33ba105
Wrong 098b4bb76937c6f014cb16be1f80fc518978fc86e1efcf755c2904137e69d1ce
Allocate bf50d4c064d4ec00d8433fb4cb0b0d62f378aaab506e6fc1b0699805b671e02b
Fallback 22e88c30ea6e1340c245777f0f8eec0893d2dff9d8b47632322acd9202ef4b28
CASES
reject "$driver" worker Worker "$tmp/echo.json" "$tmp/echo.ukehi"
"$driver" printer stats_consumer > "$tmp/printer"
[ "$(digest "$tmp/printer")" = 832cb06ea4a3b846e9e78c54cf237aa28122d3c064887b70e7f1bb66b22fad66 ]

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
