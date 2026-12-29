# Private package builds for the Core and source witness audits.
build_kernel_tool() {
    local package=$1
    mkdir "$work/$package"
    cp -R "$here/$package"/{Kamotsu.toml,src} "$work/$package/"
    if [[ -n ${KAMOTSU:-} ]]; then
        "$KAMOTSU" --package "$work/$package" build >&2
    else
        (cd "$here/../../../.." &&
            cargo run --locked --offline --quiet -p kamotsu --bin kamotsu -- --package "$work/$package" build >&2)
    fi
}

select_runner() {
    [[ -z $runner ]] || return 0
    runner=$(cd "$root" && cargo build --locked --offline -p kamotsu --example native_kernel_audit \
        --message-format=json-render-diagnostics | jq -ser '
            [.[] | select(.target.name == "native_kernel_audit" and .executable) | .executable]
            | if length == 1 then .[0] else error("missing unique audit runner") end')
}
