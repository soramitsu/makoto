# What the generator of the obligations refuses in the contract of a host
# operation, whoever made the Core: a precondition of os_recv (H1), and a
# promise of os_random about the bytes that it wrote (H4). The edited clauses
# are well typed (kotowari/09 section 4, S2-31, and 04 section 9.12).
. "$here/lib-core.sh"
. "$here/lib-validate.sh"
validator
copy "$fixtures/services/s2_31_intrinsic_shapes" shapes
"$makotoc" emit-core shapes > shapes.json 2> emitted || { cat emitted >&2; exit 1; }
flat shapes.json > parts
core_goals shapes.json --rules=2 --json > kept
note 'the contracts of the fixture are admitted'
nowhere='"span":{"file":4294967295,"hi":0,"lo":0}'
at_least() { printf '{"kind":{"Binary":["%s",%s,{"kind":{"Int":"0"},%s,"ty":"MathInt"}]},%s,"ty":"Bool"}' "$1" "$2" "$nowhere" "$nowhere"; }
lifted() { printf '{"kind":{"Lift":{"kind":%s,%s,"ty":{"Int":"%s"}}},%s,"ty":"MathInt"}' "$1" "$nowhere" "$2" "$nowhere"; }
refused_shape() { # OPERATION REASON EDITS
    cp shapes.json edited.json
    graft edited.json "$3"
    must "$keep/core-check" validate edited.json
    status=0
    core_goals edited.json --rules=2 --json > out 2> err || status=$?
    must test "$status" != 0
    must test "$(cat out err | grep -c 'U0008')" = 1
    must test "$(cat out err | grep -Ec '"severity":"error"|^error\[')" = 1
    must grep -qF "error[U0008]: host record \`@builtin::$1\`: $2" out err
    note "$1 is refused: $2"
}
index_of_host() { sed -n "s/^\\(\\.fns\\[[0-9]*\\]\\)\\.intrinsic\\.Host \"$1\"\$/\\1/p" parts; }
receive=$(index_of_host Recv)
must grep -qxF "$receive.params[3].local 3" parts
refused_shape os_recv 'a `requires` clause (H1: the runtime validates every argument)' "push $receive.requires {\"origin\":\"Intrinsic\",\"prop\":$(at_least Gt "$(lifted '{"Local":3}' Usize)"),$nowhere}"
random=$(index_of_host Random)
must grep -qxF "$random.params[1].local 1" parts
must grep -qxF '.spec_fns []' parts
bytes_='{"Seq":{"Int":"U8"}}'
count=$(lifted '{"Local":1}' Usize)
written="{\"kind\":{\"SeqSubrange\":[{\"kind\":{\"View\":{\"kind\":{\"Local\":0},$nowhere,\"ty\":{\"Slice\":{\"Int\":\"U8\"}}}},$nowhere,\"ty\":$bytes_},{\"kind\":{\"Int\":\"0\"},$nowhere,\"ty\":\"MathInt\"},$count]},$nowhere,\"ty\":$bytes_}"
stream="{\"kind\":{\"Call\":[0,[$count]]},$nowhere,\"ty\":$bytes_}"
same="{\"kind\":{\"Binary\":[\"Eq\",$written,$stream]},$nowhere,\"ty\":\"Bool\"}"
promise="{\"kind\":{\"Binary\":[\"Implies\",$(at_least Ge "$(lifted '"Result"' I64)"),$same]},$nowhere,\"ty\":\"Bool\"}"
refused_shape os_random '`written(out)` outside the eight crypto records (H4)' "push $random.ensures {\"origin\":\"Intrinsic\",\"prop\":$promise,$nowhere}
push .spec_fns {\"body\":{\"kind\":\"SeqEmpty\",$nowhere,\"ty\":$bytes_},\"decreases\":[],\"locals\":[{\"ghost\":false,\"mutable\":false,\"origin\":{\"Source\":{\"name\":\"n\",\"shadow\":0}},$nowhere,\"ty\":\"MathInt\"}],\"name\":{\"module\":\"main\",\"name\":\"stream\"},\"params\":[0],\"public\":false,\"recursive\":false,\"requires\":[],\"ret\":$bytes_,\"sealed\":false,$nowhere}"
