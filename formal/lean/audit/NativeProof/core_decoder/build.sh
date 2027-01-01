# Private package builds for the Core and source witness audits.
build_kernel_tool() {
    local package=$1
    mkdir "$work/$package"
    cp -R "$here/$package"/{Kamotsu.toml,src} "$work/$package/"
    "${KAMOTSU:-kamotsu}" --package "$work/$package" build >&2
}

select_runner() {
    [[ -z $runner ]] || return 0
    . "$here/production/tools.sh"
    production_kernel_runner
    runner=$work/kernel_runner
}
