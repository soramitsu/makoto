# Drop the contracts and loop invariants of a module or of its companion. The
# prover checks them, and a release has no code for them. The Makoto compiler
# would evaluate their recursive models at each step of a loop. Every other
# line stays. A declaration of a companion keeps its semicolon. Its examples
# go, because the compiler takes an example only for a function with a contract.
#   awk -f plain.awk MODULE.mkt
# With -v steps=1 the proof steps go too: proof blocks, ghost variables and
# assertions outside tests.
{ match($0, /^ */); indent = RLENGTH }
/^#\[test\]$/ { test = 1 }
steps && !skip && !step && /^ *proof \{/ { step = /\{$/ ? "block" : "}"; from = indent; if (/\}$/) step = ""; next }
steps && !skip && !step && !test && /^ *(assert|ghost let) / { step = ";" }
!skip && !step && /^example / { step = ";" }
step == "block" && indent == from && /^ *\}$/ { step = ""; next }
step { if (substr($0, length($0)) == step) step = ""; next }
/^ *(requires|ensures|invariant) / { skip = 1; clause = indent; depth = 0 }
skip && indent <= clause && /^ *(decreases |uses |\{$|\{\}$)/ { skip = 0 }
skip { text = $0; depth += gsub(/[({[]/, "", text) - gsub(/[])}]/, "", text) }
skip && depth == 0 && /;$/ { print ";"; skip = 0; next }
skip && indent < clause { print "plain.awk: unexpected end of a clause: " $0 > "/dev/stderr"; exit 1 }
!skip { print }
/^\}$/ { test = 0 }
END { if (skip || step) exit 1 }
