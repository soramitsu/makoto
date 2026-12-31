# A proof term of the type of the goal's definition is no proof of the goal:
# row 10 of the table in kotowari/06-bootstrap.md section 4. The goal is
# G1 : Prop, so a replay that took the statement from the type of G1 would
# accept each term of type Prop. The envelope of the evidence is right, and
# only the term is hostile.
. "$here/lib-lean.sh"
. "$here/lib-soundness.sh"
export ELAN_HOME="$elan" KAMOTSU_JOBS=1
name=proof_term_of_goal_type
id='main::main#s0.assert.1'
fixture $name
json --package $name check
brief
json --package $name build --release --unreviewed
brief
cd $name
certificate=target/release/$name.ofuda
cp -R "$(released .)" ../release
cp $certificate ../certificate
good=target/release/$name.evidence/$(evidence_of $certificate "$id")
cp "$good" ../good
# The name of a constant in parts, and its number in the table of names.
hostile() { # PART ...
    names='["a"]' at=0
    for part do names="$names,[\"s\",$at,\"$part\"]" at=$((at + 1)); done
    cp ../good ../hostile
    graft ../hostile "set .decls []
set .exprs [[\"c\",$at,[]]]
set .levels []
set .names [$names]
set .proof 0"
}
for constant in 'MakotoPkg Goals G1' True; do
    note "the constant $constant"
    # The parts have no blanks.
    # shellcheck disable=SC2086
    hostile $constant
    present $certificate "$id" ../hostile
    json verify --unreviewed $certificate target/release/$name
    brief
    rm -rf target/release/*
    cp -R ../release/. target/release/
done
note 'The release as it was'
run verify --unreviewed $certificate target/release/$name
