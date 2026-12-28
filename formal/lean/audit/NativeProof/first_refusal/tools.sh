# Build the observers once per test, in disposable package copies.
build_tool() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name/"{Kamotsu.toml,src} "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
    echo "$work/$name/target/debug/$name"
}
SUBMISSION_PLAN=${SUBMISSION_PLAN:-$(build_tool submission_plan)}
SUBMISSION_TRACE=${SUBMISSION_TRACE:-$(build_tool submission_trace)}
export SUBMISSION_PLAN SUBMISSION_TRACE
cases=$here/first_refusal/cases.json
