# The generator that libraries/iroha_pasta ships for its curve Vesta, on a
# fresh copy of the revision in libraries/sources.toml. The part needs a Git
# checkout with that revision: libraries/iroha_pasta, or IROHA_PASTA.
# It has no transcript. Every answer that matters is checked here or in
# lib-pasta.sh, so check.sh only needs the script to end with 0. The part
# source-bundle-pasta runs the same commands on earlier revisions.
. "$here/lib.sh"
revision=$(awk '/^\[/ { on = $0 == "[libraries.iroha_pasta]" } on && /^revision = / { gsub(/"/, "", $3); print $3 }' "$root/libraries/sources.toml")
must test ${#revision} = 40
checkout=${IROHA_PASTA:-$root/libraries/iroha_pasta}
[ -e "$checkout/.git" ] || skip "there is no Git checkout of iroha_pasta at $checkout"
export GIT_ALLOW_PROTOCOL=file GIT_NO_LAZY_FETCH=1
[ "$(git --no-replace-objects -C "$checkout" cat-file -t "$revision" 2> /dev/null)" = commit ] ||
    skip "the checkout $checkout does not have the revision $revision"
mkdir pasta
local_git() { git --no-replace-objects -C pasta "$@"; }
local_git init --quiet --object-format=sha1
local_git fetch --quiet --depth=1 "$(CDPATH='' cd "$checkout" && pwd -P)" "$revision"
local_git checkout --quiet --detach FETCH_HEAD
must test "$(local_git rev-parse HEAD)" = "$revision"
note "iroha_pasta $revision"

# This compiles the front end, so it comes after the reasons to skip.
. "$here/lib-pasta.sh"
# Git also sees a changed file mode, which the comparison in `vesta` does not.
generated --check
changes=$(local_git status --porcelain --untracked-files=all)
must test -z "$changes"
note 'Nothing in the checkout has changed'
vesta
