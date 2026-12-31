# Programs that drop their values on every way out, and the packages of
# examples/0.2, under AddressSanitizer and ThreadSanitizer. Only the recipe for
# macOS on arm64 has them.
. "$here/lib-package.sh"
[ "$(uname -sm)" = 'Darwin arm64' ] || skip 'because the sanitizers of the recipe need macOS on arm64'
for name in s2_20_moved_on_one_branch s2_40_drops_on_question_and_break amount split sorted router fees kvstore echo; do
    case $name in
        s2_*) copy "$fixtures/services/$name" "$name" ;;
        *) example $name ;;
    esac
    json --package $name test --native --sanitize
    for report in AddressSanitizer LeakSanitizer ThreadSanitizer; do
        if grep -q "$report" "$log/$step.out" "$log/$step.err"; then echo "$0: $name: $report" >&2; exit 1; fi
    done
    brief
    # The same cases in every mode.
    for mode in interpreter native asan tsan; do
        sed -En "s/^(test|example) $mode (.*) passed\$/\\1 \\2/p" "$log/$step.out" > cases.$mode
        must cmp cases.interpreter cases.$mode
    done
    grep -Ev '^(test|example) (native|asan|tsan) ' "$log/$step.out" > kept
    mv kept "$log/$step.out"
done
