# A certificate of language 0.2 given to a kamotsu of language 0.1, which has
# to refuse the unknown fields in its decoder. KAMOTSU_01 names that program.
. "$here/lib.sh"
[ -n "$reader" ] || skip 'needs a kamotsu of language 0.1, named by KAMOTSU_01'
copy "$fixtures/services_gate/gate" gate
cd gate
json build --release --unreviewed
brief
status=0
"$reader" --message-format json verify target/release/gate.ofuda target/release/gate > said 2>&1 || status=$?
must test "$status" = 1
must grep -q O0603 said
must grep -q 'refused at verification step 1' said
note 'refused at verification step 1 with O0603'
