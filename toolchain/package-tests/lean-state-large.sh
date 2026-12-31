# A state of 4097 bytes. A call sets the last one and always replies false, so
# only a true reply, which Lean has to consider, shows the write after it: the
# same byte in both functions, and another in the changed one.
. "$here/lib-state.sh"
with_lean
step_package source
echo '#[derive(Copy)] pub struct Frame { bytes: [u8; 4096], ready: bool }' > source/src/step.spec.mkt
echo 'fn refresh(s:&mut Frame) -> bool { s.ready = true; false }' > source/src/step.mkt
state='Frame { bytes: [0u8; 4096], ready: '
for name in exact preview; do
    update='s.bytes[4095] = s.bytes[4095] ^ 1;'
    [ $name = exact ] || update='let last = s.bytes[4095]; s.bytes[4095] = last ^ 1;'
    declared source $name 's:&mut Frame' "${state}false } => ${state}true }"
    defined source $name 's:&mut Frame' "
    let changed = refresh(&mut s);
    if changed { $update }
    0
"
done
learn source --compare all lean-full-state ../proof
proved
flat proof/learn.json | grep '^\.equivalence\.' > report
states report << 'END'
equivalence.status "proved"
equivalence.method "core-lean-full-state-v1"
equivalence.input_coordinates 4097
equivalence.mutable_parameters[0] 0
equivalence.opaque_helpers[0] "step::refresh"
equivalence.lean.protocol "lean4-leanchecker-v1"
END
for member in mutable_parameters opaque_helpers; do must test "$(grep -c "^\\.equivalence\\.$member\\[" report)" = 1; done
sed 's/\(kernel_digest\) .*/\1 KERNEL/' report | record 'the equivalence'
replay proof --equivalence lean-full-state
proved
note 'another bit of the last byte'
once source/src/step.mkt 'last ^ 1' 'last ^ 2'
learn source --compare all lean-full-state ../bad
refuses
must test ! -e bad
