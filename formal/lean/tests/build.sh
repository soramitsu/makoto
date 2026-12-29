# Shared by the Lean test launchers. Build in a fresh package so neither
# Kamotsu nor Lean writes generated artifacts into the authored test sources.
build_driver() {
    mkdir -p "$work/$1"
    cp -R "$tests/$1/Kamotsu.toml" "$tests/$1/src" "$work/$1/"
    if ! "${KAMOTSU:-kamotsu}" --package "$work/$1" build > "$work/$1.log" 2>&1; then
        cat "$work/$1.log" >&2
        exit 1
    fi
}

build_producer() {
    build_driver producer
    producer="$work/producer/target/debug/lean_producer"
    appendix="$tests/../../../kotowari/A1-logic-encoding.md"
    if ! "$producer" 0 "$appendix"; then
        echo "Producer wrapper or frontend options differ from A1" >&2
        exit 1
    fi
    export producer appendix
}

# These are also checked against the normative text by lean_producer.
fixed='-DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096'
export fixed
