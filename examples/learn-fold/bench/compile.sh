# Append a private adapter to the same translation unit as both functions.
# Keep the generated package entry point separate from the benchmark main.
compile_tree() {
    case $kind in
        1|2) bridge="fold" ;;
        3|4|5) bridge="tree-outputs" ;;
        6|7) bridge="length-tree" ;;
        8) bridge="stream-tree" ;;
        9|10|11|12) bridge="stop-tree" ;;
        13) bridge="stream-count" ;;
    esac
    "$makotoc" emit-core "$package" > "$tmp/core.json"
    jq -er --argjson kind "$kind" --arg item "$item" --arg target "$target" \
        -f "$bench/bridge.jq" "$tmp/core.json" > "$tmp/layout.h"
    "$makotoc" emit-c --release "$package" > "$tmp/generated.c"
    case $kind in
        3|4|5) ;;
        *)
            descents=2
            if [ "$kind" = 2 ]; then descents=3; fi
            if [ "$(grep -c 'mk_descend:' "$tmp/generated.c")" != "$descents" ]; then
                echo "missing iterative fold in release C" >&2
                exit 1
            fi ;;
    esac
    cat > "$tmp/tree.c" <<EOF
#define main package_entry
#include "generated.c"
#undef main
#include "layout.h"
#include "learn-$bridge/bench.c"
#include "runner.c"
EOF
    clang -std=c11 -O3 -pthread -fPIC -D_POSIX_C_SOURCE=200809L -D_DARWIN_C_SOURCE \
        -iquote "$root/examples" -iquote "$bench" "$tmp/tree.c" -o "$tmp/tree"
}
