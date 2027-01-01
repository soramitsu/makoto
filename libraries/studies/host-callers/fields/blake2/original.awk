# Print the BLAKE2 module with its ten tests as they were before the study. Four
# tests have more loop invariants and proof blocks. Remove exactly these.
BEGIN {
    edges = "streaming_block_edges_and_forks"
    long = "streamed_512_crosses_a_full_block"
    short = "personalized_256_resumes_after_a_full_block"
    range = "range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically"
    blocks[edges] = 4; blocks[long] = 2; blocks[short] = 1; blocks[range] = 0
    add(edges, "state.bytes as int <= n as int")
    add(edges, "n <= 385 ==> state == stream_state(pattern_hash(n as int), pattern_words(n as int), n as int)")
    add(edges, "n <= 385 ==> input == pattern_input(n as int)")
    add(edges, "n == 386 ==> state == stream_state(pattern_hash(385), pattern_words(385), 385)")
    add(edges, "state.bytes == (if n < 385 { n } else { 385 })")
    add(long, "initial.inner.bytes as int <= i as int")
    add(long, "initial.inner.bytes == i")
    add(long, "i <= 129")
    add(long, "i <= 128 ==> initial.inner.h == START512 && initial.inner.words == packed(data, 0, i as int)")
    add(long, "i == 129 ==> initial.inner.h == blocks(data, 64, 1) && initial.inner.words == packed(data, 128, 1)")
    add(short, "i <= 129")
    add(short, "data == ramp(i as int)")
    add(range, "expected.bytes as int <= i as int")
}
function add(name, fact) { left[name, "        invariant " fact] = 1; facts++ }
function refuse(text) { print "original.awk: " text > "/dev/stderr"; failed = 1; exit 1 }
/^#\[test\]$/ { test = 1; name = ""; print; next }
test && name == "" { name = $2; sub(/\(.*/, "", name); print; next }
test && /^}$/ {
    if (name in blocks) { if (seen[name] != blocks[name]) refuse("other proof blocks in " name); tests++ }
    test = 0
}
# Only facts belong in a removed proof block.
test && name in blocks && /^ +proof \{$/ { proof = 1; seen[name]++; close_line = $0; sub(/proof \{/, "}", close_line); next }
proof && $0 == close_line { proof = 0; next }
proof {
    if ($0 !~ /^ +(assert |edge_digest\(|pattern_step\()[^;{}]+;?$/ && $0 !~ /^ +== [^;{}]+;$/) refuse("review " $0)
    next
}
test && ((name, $0) in left) {
    if (left[name, $0] != 1) refuse("repeated" $0)
    left[name, $0] = 0; removed++; next
}
{ print }
END { if (!failed && (tests != 4 || removed != facts || test || proof)) { print "original.awk: review the BLAKE2 tests" > "/dev/stderr"; exit 1 } }
