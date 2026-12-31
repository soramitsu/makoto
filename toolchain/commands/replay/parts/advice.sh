# The registry part of an audit. The rest of the output comes from the
# compiler front end and is cut off: text from the line `capabilities` on,
# JSON other than the registry object, and messages after the first refusal.
if [ "${replay:-}" != part ]; then echo "$0: check.sh runs this part" >&2; exit 2; fi
. "$shared/lib.sh"
. "$parts/objects.lib"

audit() {
    run "$@"
    # Verification that is pending is no finding of the index.
    sed "\$s/^run $step 3 /run $step 0 /" "$log/index" > "$log/new" && mv "$log/new" "$log/index"
    awk '
    part == "" || FNR == 1 { part = part "x"; cut = 0 }
    # A program without its stages cannot go on after the index.
    /this installation is not complete/ { if (!stopped++) print "(the stages are missing)" > said; next }
    part == "x" && /^\{/ {
        if (match($0, /"registry":\{.*\},"schema"/)) { found = 1; print substr($0, RSTART, RLENGTH - 9) > kept }
        else if (/"kind":"diagnostic"/ && !refused++) print > kept
        next
    }
    /^capabilities$/ || /^kamotsu: / || /^ +[A-Z][a-z]+  / || (/^error\[/ && refused++) { cut = 1 }
    /^registry / { found = 1 }
    cut || (found && FILENAME != output) { next }
    { print > (FILENAME == output ? kept : said) }' output="$log/$step.out" kept="$log/kept" said="$log/said" "$log/$step.out" "$log/$step.err"
    for end in kept:out said:err; do
        : >> "$log/${end%:*}"
        mv "$log/${end%:*}" "$log/$step.${end#*:}"
    done
}

# index TEXT  An index file with the packages a and b as they are in the lock.
listed() {
    printf 'format = 1\nregistry = "m"\n%s\n' "$1" > index.toml
}
entry() {
    printf '[[packages]]\nname = "%s"\nversion = "%s"\nurl = "%s"\nrevision = "%s"\nsha256 = "%s"\n%s\n' "$1" "$2" "$3" "$R" "$4" "${5:-}"
}

library a one '[dependencies]
b = { path = "../b" }
'
library b two
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
a=$(sealed t/a)
b=$(sealed t/b)
listed "$(entry a 0.1.0 https://github.com/o/a "$a"; entry b 0.1.0 https://github.com/o/b "$b")"
audit --package b audit --index index.toml
audit --message-format json --package b audit --index index.toml
digest=$(sed -n 's/^registry m (\(sha256:[0-9a-f]*\)).*/\1/p' "$log/$step.out")
[ -n "$digest" ] || digest=$(sed -n 's/.*"index_digest":"\([^"]*\)".*/\1/p' "$log/$step.out")
audit --package b audit --index index.toml --expect-index "$digest"
audit --package b audit --expect-index "$digest" --index index.toml
audit --package b audit --expect-index "$D" --index index.toml
audit --message-format json --package b audit --expect-index "$D" --index index.toml
audit --package b audit --index absent
audit --package b audit --index b
audit --package absent audit --index index.toml
audit audit --index index.toml
for more in 'yanked = true' 'advisory = "use 0.1.1 \"now\"\n"' 'yanked = true
advisory = "é"' 'yanked = false' 'advisory = " "'; do
    listed "$(entry a 0.1.0 https://github.com/o/a "$a"; entry b 0.1.0 https://github.com/o/b "$b" "$more")"
    audit --package b audit --index index.toml
    audit --message-format json --package b audit --index index.toml
done
# Releases that the index has with another pin or not at all.
listed ''
audit --package b audit --index index.toml
audit --message-format json --package b audit --index index.toml
listed "$(entry a 0.1.0 https://github.com/o/a "$S"; entry b 0.1.1 https://github.com/o/b "$b" 'yanked = true')"
audit --package b audit --index index.toml
listed "$(entry a 0.1.0 https://github.com/o/other "$a" 'yanked = true'; entry b 0.1.0 https://github.com/o/b "$b" 'yanked = true')"
audit --package b audit --index index.toml
# The lock and its objects.
printf x > b/Kamotsu.toml
audit --package b audit --index index.toml
rm b/Kamotsu.toml
printf x > "b/objects/$b/new"
audit --package b audit --index index.toml
rm -r "b/objects/$b"
audit --package b audit --index index.toml
printf x > b/Kamotsu.sources.lock
audit --package b audit --index index.toml
# A registry selection.
library a one '[dependencies]
b = { registry = "m", version = "^0.1" }
'
a=$(sealed t/a)
listed "$(entry a 0.1.0 https://github.com/o/a "$a" 'yanked = true'; entry b 0.1.0 https://github.com/o/b "$b")"
for selected in m other; do
    pack '[edges.a.b]
registry = "m"
version = "^0.1"

[edges.b]' 'root_requirement = "*"

[registry.versions]
a = "0.1.0"
b = "0.1.0"' a b
    sed "s/^name = \"m\"/name = \"$selected\"/" b/Kamotsu.sources.lock > lock
    cp lock b/Kamotsu.sources.lock
    audit --package b audit --index index.toml
    audit --message-format json --package b audit --index index.toml
done
sed 's/^registry = "m"/registry = "other"/' index.toml > other.toml
pack '[edges.a.b]
registry = "m"
version = "^0.1"

[edges.b]' 'root_requirement = "*"

[registry.versions]
a = "0.1.0"
b = "0.1.0"' a b
audit --package b audit --index other.toml
audit --message-format json --package b audit --index other.toml
