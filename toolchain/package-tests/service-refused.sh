# Programs that the front end of language 0.2 refuses, each at the line that
# its source marks with the code (kotowari/09 section 4). A header in every
# source says which clause it is about.
. "$here/lib.sh"
# The order of the accepted goals is part of the text.
export KAMOTSU_JOBS=1
for case in s2_01_match_moves_borrowed_payload:E0661 s2_11_box_used_after_move:E0650 s2_12_vec_and_element_loan:E0660 \
    s2_13a_lock_body_uses_net:E0702 s2_14_spawn_captures_borrow:E0703 s2_15a_total_calls_partial:E0738 \
    s2_15b_loop_without_decreases:E0737 s2_19_cycle_through_fn_value:E0740 s2_21_write_through_shared:E0662 \
    s2_25_stream_dropped_on_error_path:E0665 s2_26_polymorphic_recursion:E0419 s2_36a_linear_left_on_question_path:E0665 \
    s2_36b_linear_left_on_break_path:E0665 s2_41_spawn_moves_reference:E0703 s2_42_total_coerces_partial:E0738; do
    name=${case%:*}
    copy "$fixtures/services/$name" "$name"
    marked "$name" "${case##*:}"
    refused "$name"
done

note 'S2-29: the effect of a dependency and the capabilities of the root'
cp -R "$fixtures/services/s2_29_dependency_dials" dials
chmod -R u+w dials
accepted dials/root
once dials/root/Kamotsu.toml 'net = true' 'net = false'
run --package dials/root check
note 'S2-30: a host operation in a package of language 0.1'
copy "$fixtures/services/s2_30_manifest_01_host_call" old
run --package old check
run --package old build
run --package old build --release --unreviewed
unpublished old
note 'A directory with another table of host contracts is not used'
copy "$fixtures/services/s2_31_intrinsic_shapes" shapes
mkdir table
awk '{ print } /^pub fn os_recv\(/ { print "    requires n > 0" } /^pub fn os_random\(/ { print "    ensures result >= 0 ==> written(out) == written(out)" }' \
    "$root/std/intrinsics.spec.mkt" > table/intrinsics.spec.mkt
must test "$(diff "$root/std/intrinsics.spec.mkt" table/intrinsics.spec.mkt | grep -c '^>')" = 2
json --package shapes check
brief
export KAMOTSU_STD_DIR="$work/table"
json --package shapes check
brief
unset KAMOTSU_STD_DIR

# Every program for this section is used by a part, belongs to language 0.2
# and says what it is for.
for path in "$fixtures"/services/*; do
    name=${path##*/}
    grep -q "$name" "$here"/service-*.sh || { echo "$0: no part uses $name" >&2; exit 1; }
    case "$name" in s2_30_*) version_=0.1.0 ;; *) version_=0.2.0 ;; esac
    told=
    for manifest in "$path/Kamotsu.toml" "$path"/*/Kamotsu.toml; do
        [ -f "$manifest" ] || continue
        must grep -q "makoto = \"$version_\"" "$manifest"
        for source in "${manifest%/*}"/src/*; do
            head -1 "$source" | grep -Eq '^// (Soundness|Proposed soundness) fixture S2-' || continue
            for words in 'kotowari/09-services.md' 'Required:' 'An (unsound|implementation) '; do must grep -Eq "$words" "$source"; done
            told=1
        done
    done
    must test -n "$told"
done
note "$(for path in "$fixtures"/services/*; do echo "$path"; done | wc -l | tr -d ' ') programs"
