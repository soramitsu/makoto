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
    "$reader" code "$work/image" "$work/key" > "$work/body"
    "$reader" constants "$work/image" "$work/constants" > "$work/table"
    "$machine" bind "$work/image" "$work/key" "$work/body" > "$work/bound"
    head -n 1 "$work/bound" > "$work/meta"
    tail -c "+$((1+$(wc -c < "$work/meta")))" "$work/bound" > "$work/code"
    "$machine" seed-range "$work/code" "$work/table" "$work/meta" > "$work/range"
    if [ "$symbol" = _mk_crc64_update ]; then
        : > "$work/seed"
    else
        "$reader" text "$work/image" "$work/range" > "$work/seed"
    fi
}

crc64_verify() {
    : "${observation:?}" "${mode:?}" "${native:?}"
    "$machine" "$observation" "$work/code" "$work/table" "$work/meta" "$work/seed" > "$work/edges"
    "$machine" "$mode" "$work/code" "$work/edges" > "$work/packet"
    head -n 1 "$work/packet" > "$work/report"
    "$machine" print "$work/report" > "$work/receipt"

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
