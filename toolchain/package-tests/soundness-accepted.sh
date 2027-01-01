# The rows of the table in kotowari/06-bootstrap.md section 4 that are
# accepted, 16, 19, 20, 21 and 24, from `prove` to a verified release under
# the Lean profile. soundness-goals.sh looks at their goals and definitions.
. "$here/lib-lean.sh"
. "$here/lib-soundness.sh"
export ELAN_HOME="$elan" KAMOTSU_JOBS=1
for name in range_hypothesis_in_quantifier spec_id_result_refinement empty_main_no_capabilities join_excludes_returning_arm byte_match_fallback; do
    fixture $name
    json --package $name check
    brief
    json --package $name prove
    brief every
    json --package $name build --release --unreviewed
    brief
    cd $name
    flat target/release/$name.ofuda | grep -E '^\.(stage|assumptions|summary)|^\.obligations(\[[0-9]+\]\.(id|class|status))? ' | record "target/release/$name.ofuda"
    must test -d target/release/$name.evidence
    json verify --unreviewed target/release/$name.ofuda target/release/$name
    brief
    cd ..
done
note 'What the program without a capability is granted, uses and can reach'
json --package empty_main_no_capabilities audit
