# Accepted programs of kotowari/09 section 4 as native code: a forged handle,
# calls of the right instance, and values that are dropped on every way out,
# under the sanitizers.
. "$here/lib.sh"
start() { copy "$fixtures/services/$1" "$1"; note "$1"; accepted "$1"; }
start s2_27_forged_handle
json --package s2_27_forged_handle build
brief
program s2_27_forged_handle/target/debug/s2_27_forged_handle
start s2_38b_instance_dispatch_native
json --package s2_38b_instance_dispatch_native run
json --package s2_38b_instance_dispatch_native build
brief
program s2_38b_instance_dispatch_native/target/debug/s2_38b_instance_dispatch_native
for name in s2_20_moved_on_one_branch s2_40_drops_on_question_and_break; do
    start $name
    json --package $name test
    brief
done
