# Generate Vesta from Pallas

## Standalone Makoto filter

The [Makoto generator](src/main.mkt) reads one source on standard input
and writes its specialization on standard output. It accepts up to
65,536 ASCII bytes. A rejected input produces no partial source.
Use a writable scratch directory in `WORK` and set `pkg` to the
`libraries/iroha_pasta` directory in the [standalone kit](../../README.md).

```sh
src=libraries/generators/iroha_pasta
driver=target/toolchain/makoto-package
"$driver" freeze "$src" "$WORK/vesta.lock"
"$driver" build-locked "$src" "$WORK/vesta.lock" > "$WORK/vesta.c"
cc -std=c11 -O1 "$WORK/vesta.c" -o "$WORK/vesta"
sh "$src/vesta-test.sh" "$WORK/vesta" "$pkg"
"$WORK/vesta" < "$pkg/src/pallas.mkt" > "$WORK/vesta.mkt"
"$WORK/vesta" < "$pkg/src/pallas.spec.mkt" > "$WORK/vesta.spec.mkt"
```

The test compares both outputs with the pinned sources, exercises
identifier boundaries and rejects oversized and non-ASCII input.
The source proofs cover safety and termination. The output comparisons
test agreement with the existing generator.

## Independent Wasm reference

`iroha_pasta` implements the same curve operations over two field types. Makoto 0.1 requires concrete functions for each. The library generates its Vesta implementation and specification by substituting the field and curve names in its Pallas sources. Its `Kamotsu.toml` declares both inputs, both outputs and the SHA-256 of the checked-in `tools/vesta.wasm`. The tool imports only `kamotsu.read` and `kamotsu.write`. [Generator declaration](https://github.com/soramitsu/makoto-iroha-pasta/blob/e47c60f9f04448d527f534af7af113c430ce40d2/Kamotsu.toml)

Run these commands from the Makoto repository root with Python 3.11 or newer, Git and Kamotsu on PATH. The checkout helper fetches the catalog revision into an empty directory and verifies its source SHA-256. Kamotsu then checks the two generated files exactly as shipped. [Library catalog](../../sources.toml)

```sh
work=$(mktemp -d)
python3 -B - "$work" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, "libraries")
from checkout import checkout, load_sources

name = "iroha_pasta"
pin = load_sources(Path("libraries").resolve())[name]
checkout(Path(sys.argv[1]).resolve(), name, pin, check=False)
PY
pkg="$work/iroha_pasta"
kamotsu --package "$pkg" generate --check &&
  test -z "$(git -C "$pkg" status --porcelain --untracked-files=all)"
```

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `tools/vesta.wasm` | 899 | `dfb4c3fa464afc38841fd62ef0471eb714053f769fec04c2bf1342e9bd8c31aa` |
| `src/vesta.mkt` | 8,725 | `e623defefebb8a94e2a6b09398f3b9063d9a34f58a1ca1d296542804b23b21bf` |
| `src/vesta.spec.mkt` | 2,148 | `89699452d03158c0de743bae176985cb8bf5ec9411b8c8fad2eeaadacb939325` |

To exercise the regression against that checkout, run the command below. It checks the pristine source archive, removes both outputs and regenerates them. It compares each result with the original Git bytes and checks that the compiler produces the same Core. It also runs the pinned tool with permission removed for its second input and then its second output. Both runs must report the denied path and preserve the previous output files.

```sh
KAMOTSU_TEST_IROHA_PASTA="$pkg" cargo test --locked --offline -p kamotsu --test iroha_pasta_generator -- --ignored --nocapture
```

The package also documents how to reproduce the pinned Wasm module from its C source. [Upstream tool build instructions](https://github.com/soramitsu/makoto-iroha-pasta/blob/e47c60f9f04448d527f534af7af113c430ce40d2/README.md#generate-vesta-from-pallas)
