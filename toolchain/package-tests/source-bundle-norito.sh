# Norito and its two dependencies at the revisions in libraries/sources.toml:
# fetched, exported as a bundle, moved, and verified without git. The Core,
# the number of files and their digest are those of three `git archive` trees.
# The checkouts are beside the catalog. CATALOG names one in another place.
. "$here/lib.sh"
export KAMOTSU_JOBS=1 GIT_ALLOW_PROTOCOL='' GIT_NO_LAZY_FETCH=1
catalog=${CATALOG:-$root/libraries/sources.toml}
libraries=$(CDPATH='' cd "$(dirname "$catalog")" && pwd -P)
catalog=$libraries/$(basename "$catalog")
names='norito sha2 simdutf8'
pinned() { awk -v name="[libraries.$2]" -v member="$1" '/^\[/ { on = $0 == name } on && $1 == member { gsub(/"/, "", $3); print $3 }' "$catalog"; }
for library in $names; do
    revision=$(pinned revision "$library")
    must test ${#revision} = 40
    [ -e "$libraries/$library/.git" ] || skip "because there is no Git checkout of $library at $libraries/$library"
    [ "$(git --no-replace-objects -C "$libraries/$library" cat-file -t "$revision" 2> /dev/null)" = commit ] ||
        skip "because the checkout $libraries/$library does not have the revision $revision"
    note "$library $revision"
done

mkdir archives control empty
ln -s "$libraries" libraries
for library in $names; do
    mkdir "archives/$library"
    git --no-replace-objects -C "$libraries/$library" archive --format=tar "$(pinned revision "$library")" > "$library.tar"
    tar -xf "$library.tar" -C "archives/$library"
    rm "$library.tar"
done
# The linked sources with their roles, sorted by path. A dependency gives its
# manifest under its own name, and its modules and scripts as they are.
for library in $names; do
    (cd "archives/$library" && find Kamotsu.toml src proofs -type f) | while read -r at; do
        to=$at
        case $at in
        *.toml) role=manifest; [ "$library" = norito ] || to=dependencies/$library/$at ;;
        *.spec.mkt) role=spec ;;
        *.proof.mkt) role=proof ;;
        *.mkt) role=module ;;
        *.proof) role=script ;;
        *) echo "$0: $library/$at has no role" >&2; exit 1 ;;
        esac
        echo "$to $role archives/$library/$at"
    done
done > unsorted
LC_ALL=C sort -k1,1 unsorted > linked
# A digest of a source is over a tag and the file.
mkdir tagged
counted=0
while read -r to role at; do
    counted=$((counted+1))
    { printf 'makoto.source.v1\0'; cat "$at"; } > "$(printf 'tagged/%06d' $counted)"
done < linked
find tagged -type f | LC_ALL=C sort | xargs openssl dgst -sha256 -r | cut -c1-64 > digests
paste -d ' ' linked digests | awk '
    { printf "%s{\"digest\":\"sha256:%s\",\"path\":\"%s\",\"role\":\"%s\"}", (NR > 1 ? "," : "["), $4, $1, $2 }
    END { printf "]" }' > tree
files=$(($(wc -l < linked)))
tree=sha256:$(digest_of source-tree tree)
json --package archives/norito audit
core=$(sed -n "s/.*front end checked norito 0.1.0 ($files source files; Core \\(sha256:[0-9a-f]*\\)).*/\\1/p" "$log/$step.out")
must test ${#core} = 71
brief
rm -rf archives

cd control
json fetch --catalog "../libraries/${catalog##*/}" --root norito
lock=$(member source_lock)
json plan
flat "$log/$step.out" > "$work/plan"
must grep -qxF '.root "norito"' "$work/plan"
must grep -qxF ".source_lock \"$lock\"" "$work/plan"
must test "$(sed -n 's/^\.packages\[[0-9]*\]\.name "\(.*\)"/\1/p' "$work/plan" | LC_ALL=C sort | tr '\n' ' ')" = "$names "
sed -n 's/^\.edges\[[0-9]*\]\.from "\(.*\)"/\1/p' "$work/plan" > "$work/from"
sed -n 's/^\.edges\[[0-9]*\]\.to "\(.*\)"/\1/p' "$work/plan" > "$work/to"
must test "$(paste -d ' ' "$work/from" "$work/to" | LC_ALL=C sort | tr '\n' ',')" = 'norito sha2,norito simdutf8,'
json bundle export export
must test "$(member source_lock)" = "$lock"
mv export ../moved
cd ../empty
rm -rf ../control
without_path "$work/empty"
json bundle verify ../moved --expect-source-lock "$lock"
flat "$log/$step.out" > "$work/check"
for equal in '.root "norito"' ".source_lock \"$lock\"" '.packages 3' ".core \"$core\"" ".files $files" ".linked_tree \"$tree\""; do
    must grep -qxF "$equal" "$work/check"
done
note 'the bundle is what git archive gives'
note 'The two dependencies change places in the lock'
sed -e 's/"\.\.\/sha2"/"..\/swap"/' -e 's/"\.\.\/simdutf8"/"..\/sha2"/' -e 's/"\.\.\/swap"/"..\/simdutf8"/' ../moved/Kamotsu.sources.lock > "$work/swapped"
must test "$(cmp -s "$work/swapped" ../moved/Kamotsu.sources.lock || echo differ)" = differ
cat "$work/swapped" > ../moved/Kamotsu.sources.lock
json bundle verify ../moved
must test "$status" = 1
must grep -qF 'edges for `norito` differ' "$log/$step.out"
