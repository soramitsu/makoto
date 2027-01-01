# Shell functions for scripts that call the prover. Set $tool and $tmp first.
# shellcheck shell=sh
# shellcheck disable=SC2034,SC2154

# Copy every package of a directory without its lock and build output.
copy_packages() {
    mkdir "$2"
    for manifest in "$1"/*/Kamotsu.toml; do
        [ -f "$manifest" ] || { echo "no packages in $1" >&2; exit 1; }
        from=${manifest%/*}
        (cd "$from" && tar -cf - --exclude ./target --exclude ./Kamotsu.lock .) > "$tmp/package.tar"
        mkdir "$2/${from##*/}"
        tar -xf "$tmp/package.tar" -C "$2/${from##*/}"
    done
}

# Run the prover without the user's settings, Lean or saved evidence.
isolated() {
    mkdir -p "$tmp/home"
    env -u LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT -u ELAN_TOOLCHAIN HOME="$tmp/home" \
        ELAN_HOME="$tmp/absent-elan" PATH=/usr/bin:/bin:/usr/sbin:/sbin KAMOTSU_EVIDENCE_CACHE=off \
        RUST_MIN_STACK=16777216 "$@"
}
for command in lean elan; do
    if (PATH=/usr/bin:/bin:/usr/sbin:/sbin command -v "$command") > /dev/null 2>&1; then
        echo "$command is visible to the prover" >&2
        exit 1
    fi
done

# prove PACKAGE ITEM ANSWER  Write the prover's JSON lines and set $status.
prove() {
    status=0
    (cd "$1" && isolated "$tool" --message-format json prove --native-proofs --item "$2") > "$3" 2> "$3.err" || status=$?
}
