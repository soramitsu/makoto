# The generator that libraries/iroha_pasta ships for its curve Vesta, at two
# revisions that libraries/sources.toml named before the present one. The tool
# is the same file in both, the curve that it reads is not. The present
# revision is the part pasta-generator, and this part does not stand for it.
# PASTA_CHECKOUTS names Git checkouts that have the revisions, with a colon
# between them.
. "$here/lib-pasta.sh"
export GIT_ALLOW_PROTOCOL='' GIT_NO_LAZY_FETCH=1 GIT_OPTIONAL_LOCKS=0
unpack() { # REVISION
    echo "${PASTA_CHECKOUTS:-$root/libraries/iroha_pasta}" | tr ':' '\n' > checkouts
    while read -r checkout; do
        [ "$(git --no-replace-objects -C "$checkout" cat-file -t "$1" 2> /dev/null)" = commit ] || continue
        git --no-replace-objects -C "$checkout" archive --format=tar --output "$work/pasta.tar" "$1" || exit 1
        rm -rf pasta
        mkdir pasta
        must tar -xf pasta.tar -C pasta
        return
    done < checkouts
    skip "no checkout in PASTA_CHECKOUTS has the revision $1 of iroha_pasta"
}
for revision in e47c60f9f04448d527f534af7af113c430ce40d2 f915d4cc44f8a5efe1aab0aa4f1be4c1e5e38c95; do
    unpack $revision
    note "iroha_pasta $revision, not the pinned revision"
    must test "$(sha < pasta/tools/vesta.wasm)" = dfb4c3fa464afc38841fd62ef0471eb714053f769fec04c2bf1342e9bd8c31aa
    vesta
done
