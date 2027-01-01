# `build` of a loop with 65535 independent elements: the program keeps the
# import of the parallel runtime of macOS, its signature is valid, and the
# results are those of the loop.
. "$here/lib.sh"
[ "$(uname -s)" = Darwin ] || skip 'because only the recipe of macOS imports dispatch_apply_f'
mkdir -p map/src
cp "$fixtures/checked-map/Kamotsu.toml" map/
cp "$root/examples/norito/benchmark/map.mkt" map/src/main.mkt
once map/src/main.mkt 'fn main() {}' '
fn main() -> u8 {
    let input = [1u64; 65535];
    let mut out = [0u64; 65535];
    mix(&mut out, &input, 3);
    if out[0] == 7537781398004257750u64 && out[65534] == 7537781398004257750u64 { 0 } else { 1 }
}
'
json --package map build
brief
built=map/target/debug/checked-map
/usr/bin/xcrun dyld_info -imports "$built" > imports
must grep -q _dispatch_apply_f imports
must /usr/bin/codesign --verify "$built"
note 'The program imports dispatch_apply_f and its signature is valid'
program "$built"
must test "$status" -eq 0
