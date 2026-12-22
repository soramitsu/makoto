# A closed stack bound for prediction and output cleanup

[`check`](src/main.mkt) borrows a forward-indexed graph and an
output slice, calls `dag::predict`, compares the returned validity
and both bytes, then confirms that every output slot is zero.
The caller allocates and disposes of the backing storage outside
this region. The driver tests a 262,145-level shared graph, a leaf
root, a short workspace and an invalid self-link. A rejected input
must still return the cleared slots. The [timed driver](../bench/README.md)
measures the same prediction function separately with clock calls.

The native result was `closed instructions bytes 135 0`. This
means zero additional bytes of stack pointer displacement inside
the checked routine under the assumptions below.

## Checked region

The reviewed `dagaudit` executable has SHA-256
`7b6a233e31d2bac99724d2b038600b5799dc6b2634acc58b54955e0ad6279532`.
Use that exact executable and its verified release certificate.
On this ARM64 build, `_mk_fn5` is the generated `check` entry.
It receives four distinct argument combinations from `main`,
matching the four calls in [the source](src/main.mkt). It reads
the two slice lengths, tests the actual child indices, fetches
cached values and clips each channel. The cleanup loops include
vectorized stores, scalar remainders and a final zero check.
This is input-dependent work. There is no depth constant in the
generated routine and the four test cases do not constrain the
control-flow proof.

The general listing reader in [learn-stack-bound](../../learn-stack-bound/README.md)
does not accept all the observed post-increment stores and other
vectorized cleanup forms. [The local reader](leaf/src/main.mkt)
is deliberately narrower in scope. It reads the complete local
`otool -tv` listing, requires one `_mk_fn5` entry and contiguous
instruction addresses, accepts only the observed ordinary mnemonics
and local transfers, and rejects any operand containing `p`,
including `sp`, `wsp` and `fp`. Calls and indirect branches fail.
It checks all 135 instructions, including both successors of each
conditional branch and all returns. The implementation calls the
unchanged [`flow::certify`](../../learn-stack-bound/src/flow.mkt)
with every displacement and budget set to zero. Its
[`bound` lemma](../../learn-stack-bound/src/flow.proof.mkt) gives
zero additional stack pointer displacement at every finite
execution prefix under that model. It does not assert termination.

## Trust boundary

The reader accepts the lowercase syntax of the reviewed listing.
It is not a general assembly verifier. Treat the listing as trusted
output from the pinned executable. The byte check and symbol review
are separate from the parser. Do not use an untrusted listing as
evidence. Makoto replays source proof goals. The unreviewed
local stage S0 backend, ARM64 interpretation, validity of memory
accesses and correspondence between the generated routine and the
source remain trusted. The caller supplies valid slice descriptors,
which can themselves occupy caller stack space, and disjoint
backing storage. Zero additional displacement does not imply a
zero-sized caller stack. The result excludes all caller frames,
storage setup and release, asynchronous work, host operations
outside the call and the audit tools' own execution. It gives no
evidence for any external provider.

## Validation

The audit executable replayed all 355 native goals and passed
its four checks under a 512 KiB process stack. The verifier
independently regenerated the same binary from the published
source. All 27 tests and examples agreed in the interpreter,
checked native, ASan and TSan. The interpreter covered 6 of
44 driver lines. The deep cases run in native `main`.

The leaf reader replayed 1,290 native proof obligations. An
independent verification reproduced its binary byte for byte.
All 43 tests and examples agreed in the interpreter, checked native
build, ASan and TSan. Its controls admit a vector store through
a general-purpose register
and a local conditional backedge. They reject a stack adjustment,
a direct stack store, a conditional branch leaving the routine
and a call. Interpreter coverage was 122/168 lines.

## Reproduce

Use the staging commands from the [benchmark](../bench/README.md#reproduce)
from the repository root, then run in the same shell on macOS ARM64.

```sh
p="$d/audit"
mkdir -p "$p"
cp -R examples/learn-stack-dag/audit/src examples/learn-stack-dag/audit/Kamotsu.toml "$p/"
kamotsu --package "$p" fmt --check
kamotsu --package "$p" test --native --sanitize --coverage-report "$p/lines.info" > "$p/test.log" 2>&1 || { cat "$p/test.log"; exit 1; }
cat "$p/test.log"
if grep -q 'result differs' "$p/test.log"; then exit 1; fi
kamotsu --package "$p" build --release --native-proofs --unreviewed
exe="$p/target/release/dagaudit"
printf '%s\n' '[capabilities]' 'allow = ["alloc"]' > "$out/audit.toml"
kamotsu --package examples/learn-stack-dag/audit verify --policy "$out/audit.toml" --unreviewed "$exe.ofuda" "$exe"
(ulimit -s 512 && "$exe")
echo "7b6a233e31d2bac99724d2b038600b5799dc6b2634acc58b54955e0ad6279532  $exe" | shasum -a 256 -c
otool -tv "$exe" > "$out/audit.txt"
l="$p/leaf"
mkdir -p "$l"
cp -R examples/learn-stack-dag/audit/leaf/src examples/learn-stack-dag/audit/leaf/Kamotsu.toml "$l/"
kamotsu --package "$l" fmt --check
kamotsu --package "$l" test --native --sanitize --coverage-report "$l/lines.info" > "$l/test.log" 2>&1 || { cat "$l/test.log"; exit 1; }
cat "$l/test.log"
if grep -q 'result differs' "$l/test.log"; then exit 1; fi
kamotsu --package "$l" build --release --native-proofs --unreviewed
tool="$l/target/release/dagleaf"
printf '%s\n' '[capabilities]' 'allow = ["env","io","fs"]' > "$out/leaf.toml"
kamotsu --package examples/learn-stack-dag/audit/leaf verify --policy "$out/leaf.toml" --unreviewed "$tool.ofuda" "$tool"
"$tool" "$out/audit.txt"
```
