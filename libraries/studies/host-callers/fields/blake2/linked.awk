# Follow every goal of the ten BLAKE2 tests from the pinned module to the trial.
#   awk -F '\t' -f linked.awk MOVED PRIOR TRIAL
# PRIOR and TRIAL come from `proofs goals`. The proof steps of the trial reuse
# some statement numbers for other claims, so MOVED names a test, an old number
# and its new one. All but one of the 27 assertions must be replayed.
function refuse(text) { print "linked.awk: " text > "/dev/stderr"; failed = 1; exit 1 }
FNR == 1 { file++ }
file == 1 && /^#/ { next }
file == 1 { tests[$1]; if ($2 != "-") moved[$1, $2] = $3; next }
FNR == 1 { next }
file == 2 { class[$1] = $2; state[$1] = $4; order[++n] = $1; next }
{ now_class[$1] = $2; now[$1] = $4; if ($4 == "open") { left++; last = $1 } }
END {
    if (failed) exit 1
    for (i = 1; i <= n; i++) {
        key = order[i]
        split(key, part, "#")
        name = part[1]; sub(/.*::/, "", name)
        if (key in now && state[key] == "replayed" && now[key] != "replayed") refuse("reopened " key)
        if (!(name in tests)) {
            if (state[key] == "open") gaps = gaps " " key
            continue
        }
        step = part[2]; sub(/^s/, "", step); label = step; sub(/\..*/, "", step); sub(/^[0-9]+\./, "", label)
        if ((name, step) in moved) step = moved[name, step]
        target = part[1] "#s" step "." label
        if (now_class[target] != class[key]) refuse("missing test goal " key " at " target)
        if (target in taken) refuse("two goals at " target)
        taken[target]
        sites[key]
        if (class[key] == "assert") { assertions++; if (now[target] == "replayed") proved++ }
    }
    # The two counters moved into the helper for the pending block.
    if (gaps != " blake2::update#s41.overflow.1 blake2::update#s64.overflow.1") refuse("other open goals of the implementation:" gaps)
    if (left != 1 || !(last in sites) || state[last] != "open") refuse("other open goals of the trial")
    if (assertions != 27 || proved != 26) refuse(proved " of " assertions " assertions replayed")
    print "26 of 27 original BLAKE2 assertions replayed."
}
