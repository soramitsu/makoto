# The digest of a plan and the approval of a command, computed here from the
# record that `plan --emit` writes, and what the lock of a locked release adds
# to them. The formula is that of the Rust test
# `record_digest_reproduces_the_original_plan_formula`, and the locks are
# those of `release_plan_digest_binds_profile_and_locked_inputs`, at revision
# 48cecfbf.
. "$tests/lib.sh"
profile=makoto-linear/3
hashed() { printf 'sha256:%s' "$(printf 'makoto.%s.v1\0%s' "$1" "$2" | sha)"; } # KIND JSON
# The text between two others. Each of them occurs once in a record.
between() { awk -v from="$1" -v to="$2" '{ at = index($0, from); s = substr($0, at + length(from)); end = to == "" ? length(s) + 1 : index(s, to); print substr(s, 1, end - 1) }'; }
value() { grep -o "\"$1\":\\(\"[^\"]*\"\\|\\[[^]]*\\]\\|null\\|true\\|false\\)" "$log/top" | sed "s/^\"$1\"://"; } # MEMBER
# The digest of the plan in a record.
planned() { # RECORD
    graph= among=
    between '"packages":[' '],"profile":' < "$1" | awk '{ gsub(/\},\{"edges":/, "}\n{\"edges\":"); print }' > "$log/packages"
    # What is not in a package, because packages have members of the same names.
    awk '{ at = index($0, "\"packages\":["); end = index($0, "],\"profile\":"); print substr($0, 1, at - 1) substr($0, end + 2) }' "$1" > "$log/top"
    while IFS= read -r line; do
        files=$(printf '%s\n' "$line" | between '"files":{' '},"name":' | sed 's/"\([^"]*\)":"\([^"]*\)"/["\1","\2"]/g')
        name=$(printf '%s\n' "$line" | between '"name":' ',"policy":')
        policy=$(printf '%s\n' "$line" | between '"policy":' '}')
        edges=$(printf '%s\n' "$line" | between '{"edges":' ',"files":{')
        graph="$graph$among[$name,\"$(hashed source-tree "[\"makoto.package-snapshot.v1\",[$files]]")\",$policy,$edges]"
        among=,
    done < "$log/packages"
    graph="[\"makoto.package-graph.v1\",$(value root),[$graph]"
    lock=$(value source_lock)
    [ "$lock" = null ] || graph="$graph,[\"source-lock\",$lock]"
    replaced=$(between '"replaced":[' '],"root":' < "$log/top" |
        sed 's/{"displaced":\([^,]*\),"package":\([^,]*\),"replacement":\([^}]*\)}/[\2,\1,\3]/g; s/,null,/,"absent",/g')
    [ -z "$replaced" ] || graph="$graph,[\"replaced\",[$replaced]]"
    hashed recipe "{\"graph\":\"$(hashed source-tree "$graph]")\",\"lock_input\":$(value lock_input),\"locked\":$(value locked),\"operation\":$(value operation),\"profile\":$(value profile),\"recipe\":$(value recipe),\"schema\":\"makoto.package-plan.v1\",\"toolchain\":$(value toolchain)}"
}
# A plan, its record and both digests. No tool belongs to these commands.
compared() { # COMMAND CLASS ARGUMENT ...
    command=$1 class=$2
    shift 2
    json plan "$@"
    plan=$(member plan_digest) allowed=$(approval "$command")
    json plan "$@" --emit "$work/record.json" ${class:+--for "$class"}
    show "$work/record.json"
    digest=$(planned "$work/record.json")
    if [ "$digest" = "$plan" ]; then note 'The plan has the digest of its record'; else note "The record has another digest: $digest"; fi
    digest=$(hashed recipe "{\"kernel\":null,\"native\":null,\"plan\":\"$digest\",\"schema\":\"makoto.package-plan.approval.v1\"}")
    if [ "$digest" = "$allowed" ]; then note 'The approval is that of the plan without a tool'; else note "The plan has another approval: $digest"; fi
}

note 'A library with a diamond of dependencies'
diamond . app
cd app
compared check check
compared 'build --release' '' --release
note 'With replacements, one of which displaces nothing'
package ../alt/leaf leaf word
file ../alt/leaf/src/word.mkt 'pub fn value() -> u8 { 13 }'
compared check check --replace leaf=../alt/leaf
package ../alt/left left left extra=../extra
package ../alt/extra extra extra
compared check check --replace left=../alt/left --replace extra=../alt/extra

note 'A root whose sources are pinned, and one in place with ranges'
cd ..
publish leaf 1.0.0 leaf
publish root 1.0.0 root leaf=../leaf
catalog repos/sources.toml root-1.0.0 leaf-1.0.0
mkdir control
cd control
run fetch --catalog ../repos/sources.toml --root root
compared check check
cd ..
index repos/index.toml leaf-1.0.0
package ranged ranged ranged leaf@^1
cd ranged
# The arguments hold no blanks.
# shellcheck disable=SC2046
run fetch $(reviewed ../repos/index.toml)
compared check check

note 'A release under a lock'
cd ..
package word word word
cd word
digests() { # The plans of an unlocked and of a locked release.
    json plan --release
    unlocked=$(member plan_digest)
    json plan --release --locked
    locked=$(member plan_digest)
}
json plan --release
usual=$(member plan_digest)
for words in --native-proofs --lean-proofs; do
    json plan --release $words
    if [ "$(member plan_digest)" = "$usual" ]; then note "$words: the same plan"; else note "$words: another plan"; fi
done
cp "$tests/lean.lock" Kamotsu.lock
digests
before=$unlocked bound=$locked
note 'The lock of another build of the toolchain'
awk '/^build = / && !done { print "build = \"sha256:" zeros "\""; done = 1; next } { print }' zeros="$(printf '%064d' 0)" "$tests/lean.lock" > Kamotsu.lock
digests
if [ "$unlocked" = "$before" ]; then note 'the unlocked plan is the same'; else note 'the unlocked plan is another'; fi
if [ "$locked" = "$bound" ]; then note 'the locked plan is the same'; else note 'the locked plan is another'; fi
