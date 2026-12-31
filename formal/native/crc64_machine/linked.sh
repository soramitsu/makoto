# shellcheck shell=sh
# Shared by the linked edge and memory drivers. The caller owns a private
# work directory and sources release/literal_tools.sh first.
crc64_collect() {
    : "${image:?}" "${work:?}" "${symbol:?}"
    reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    machine=${MAKOTO_CRC64_MACHINE:-$(literal_build crc64_machine)}
    cp "$image" "$work/image"
    printf '["%s"]\n' "$symbol" > "$work/key"
    printf '[["_mk_crc64_byte",2048]]\n' > "$work/constants"
    literal_result "$work/body" "$reader" code "$work/image" "$work/key"
    literal_result "$work/table" "$reader" constants "$work/image" "$work/constants"
    literal_result "$work/bound" "$machine" bind "$work/image" "$work/key" "$work/body"
    head -n 1 "$work/bound" > "$work/meta"
    tail -c "+$((1+$(wc -c < "$work/meta")))" "$work/bound" > "$work/code"
    literal_result "$work/range" "$machine" seed-range "$work/code" "$work/table" "$work/meta"
    if [ "$symbol" = _mk_crc64_update ]; then
        : > "$work/seed"
    else
        literal_result "$work/seed" "$reader" text "$work/image" "$work/range"
    fi
}

crc64_verify() {
    : "${observation:?}" "${mode:?}" "${native:?}"
    literal_result "$work/edges" "$machine" "$observation" "$work/code" "$work/table" "$work/meta" "$work/seed"
    literal_result "$work/packet" "$machine" "$mode" "$work/code" "$work/edges"
    head -n 1 "$work/packet" > "$work/report"
    literal_result "$work/receipt" "$machine" print "$work/report"

    out=$work/lean
    mkdir -p "$out/audit/Norito"
    sed '1d' "$work/packet" > "$out/Crc64Image.lean"
    (
        cd "$native/../lean"
        export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
        for module in Crc64Machine Crc64Residual Crc64Schedule; do
            lean -j1 -DwarningAsError=true -o "$out/audit/Norito/$module.olean" "audit/Norito/$module.lean"
        done
        lean -j1 -DwarningAsError=true -R "$out" -o "$out/Crc64Image.olean" "$out/Crc64Image.lean"
        leanchecker Crc64Image
    )
}
