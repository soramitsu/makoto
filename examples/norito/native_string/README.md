# Native Norito string library

This Makoto library exports two operations. `strings::prepare` validates UTF-8, writes
the result to its `accepted` parameter, and returns an owned `text::Text`. Invalid
UTF-8 or input longer than 65,535 bytes yields the empty value and a false flag.
`strings::encode` writes a complete compact frame into caller-owned storage and
returns the byte count. Its ordinary Makoto body calls `encoder::start`,
`encoder::write_text` and `encoder::seal` under one mutable output loan. The release
compiler can copy the text and compute its CRC in the same pass.

From the Makoto checkout, build the compiler, then emit and link the library on
Apple Silicon with the signed Norito source checkout present at `libraries/norito`.

```sh
sh toolchain/bootstrap.sh --snapshot
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
pkg=examples/norito/native_string
out=target/norito-string-public
mkdir -p "$out"
target/makoto/bin/makotoc emit-c --release --library "$pkg" > "$out/library.c"
target/makoto/bin/makotoc emit-c --header "$pkg" > "$out/library.h"
cc -std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -D_FORTIFY_SOURCE=0 \
   -Wall -Wextra -Werror -Wno-infinite-recursion -dynamiclib -Wl,-no_fixup_chains \
   -Wl,-install_name,@rpath/libnorito_string.dylib "$out/library.c" -o "$out/libnorito_string.dylib"
```

The header declares `makoto_13norito_string_7strings_prepare` and
`makoto_13norito_string_7strings_encode`. Keep the returned value unchanged while encoding.
Each call takes fresh output, schema and alignment arguments. A valid schema has 16 bytes.
A bad alignment or undersized buffer returns zero without writing. With sufficient capacity,
a schema of the wrong length returns zero after writing the compact length and text at
the payload offset. Callers may overwrite or replace the entire destination before the
next call.
