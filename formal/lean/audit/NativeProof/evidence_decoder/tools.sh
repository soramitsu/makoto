# Shared plumbing for the dispatcher and typed-reader audits. Callers
# supply absolute here, root and work directories.
. "$here/production/tools.sh"
build_observer() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name"/{Kamotsu.toml,src} "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
}

inspect_source() {
    if [[ -z ${EVIDENCE_SCHEMA:-} ]]; then
        build_observer evidence_schema
        EVIDENCE_SCHEMA="$work/evidence_schema/target/debug/evidence_schema"
    fi
    if [[ -z ${EVIDENCE_DECODER:-} ]]; then
        build_observer evidence_decoder
        EVIDENCE_DECODER="$work/evidence_decoder/target/debug/evidence_decoder"
    fi
    "$EVIDENCE_SCHEMA" schema "$root" "$here/evidence_schema" > "$work/schema"
    "$EVIDENCE_DECODER" source "$here" "$work/schema" > "$work/EvidenceSource.lean"
}

generate_payloads() {
    if [[ -z ${EVIDENCE_WIRE:-} ]]; then
        build_observer evidence_wire
        EVIDENCE_WIRE="$work/evidence_wire/target/debug/evidence_wire"
    fi
    "$EVIDENCE_WIRE" payloads "$work/schema" "$here/evidence_wire/edits.json" makoto-linear/3 > "$work/direct"
    "$EVIDENCE_DECODER" services "$here/evidence_wire/edits.json" "$here/evidence_decoder/routes.json" > "$work/services"
}

# Split the synthetic modules around np_check into $1. The lines //@ take
# text from the production modules.
split_boundaries() {
    local into=$1 module= text word file rest
    while IFS= read -r text; do
        case $text in
            '@@ '*) module=$into/${text#@@ }.mkt; : > "$module" ;;
            '//@ '*)
                read -r word file rest <<< "${text#//@ }"
                case $word in
                    item) "$EVIDENCE_DECODER" item "$root/toolchain/$file" "$rest" >> "$module"; echo >> "$module" ;;
                    lines) grep -e "$rest" "$root/toolchain/$file" >> "$module" ;;
                    *) echo "unknown fragment $text" >&2; return 1 ;;
                esac ;;
            *) if [[ $module ]]; then printf '%s\n' "$text" >> "$module"; fi ;;
        esac
    done < "$here/production/decoder/boundaries.mkt.in"
}

# PROOF_DECODER: np_check with its real decoder, profiles and goal selection
# on synthetic goals. Copy 0 is the production checker, copy N has the
# changes N-1 of changes.json.
production_decoder() {
    [[ -z ${PROOF_DECODER:-} ]] || return 0
    local changes=$here/evidence_decoder/changes.json dir=$work/decoder
    local count copy module seed replaced=()
    mkdir "$dir" "$dir/base"
    split_boundaries "$dir/base"
    mv "$dir/base/prepare.mkt" "$dir/base/data.mkt" "$dir"
    for module in "$dir/base"/*.mkt; do
        module=${module%.mkt}
        replaced+=("${module##*/}=$module")
    done
    cp "$root/toolchain/nativeproof/np_check.mkt" "$dir/check.mkt"
    count=$("$EVIDENCE_DECODER" copies "$changes")
    cat "$here/production/decoder/driver.mkt.in" > "$dir/driver.mkt"
    echo 'fn checked(which: u64, k: &mut Kernel, w: &mut World, r: &Rules, o: &Obligations, b: &Bindings, bytes: &[u8], why: &mut Vec<u8>) -> u64 uses alloc, io {' >> "$dir/driver.mkt"
    for (( copy = 0; copy <= count; copy++ )); do
        for module in check prepare data; do
            if (( copy )); then
                "$EVIDENCE_DECODER" changed "$changes" "$((copy-1))" "$module" "$dir/$module.mkt" > "$dir/text"
            else
                cp "$dir/$module.mkt" "$dir/text"
            fi
            sed "s/np_prepare::/prepare_$copy::/g; s/np_guarded_data::/data_$copy::/g" "$dir/text" > "$dir/${module}_$copy.mkt"
            replaced+=("${module}_$copy=$dir/${module}_$copy")
        done
        echo "    if which == $copy { return check_$copy::check(&mut k,&mut w,&r,&o,&b,1,&bytes,&mut why); }" >> "$dir/driver.mkt"
    done
    printf '    0\n}\n' >> "$dir/driver.mkt"
    seed=$(production_seed)
    MAKOTO_SEED=$seed sh "$here/production/build.sh" "$dir/driver.mkt" "$work/proof-decoder" "${replaced[@]}" >&2
    PROOF_DECODER=$work/proof-decoder
}
