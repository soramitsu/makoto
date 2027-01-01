#!/bin/sh
# Make the directory in which check.sh runs the test program. The recordings
# in cases/ were made in the same one.
#   layout.sh NEW_DIRECTORY
set -eu
[ "$#" -eq 1 ] || { echo "usage: layout.sh NEW_DIRECTORY" >&2; exit 2; }
mkdir "$1"
cd "$1"
mkdir pkg pkg/src pkg/output taken closed work
cat > pkg/Kamotsu.toml <<'EOF'
[package]
name = "learned"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
proof_profile = "makoto-linear/3"

[library]
modules = ["other", "tone"]
EOF
cat > pkg/src/tone.mkt <<'EOF'
pub fn exact(x: u16) -> u8 {
    (((x as u32) + 128) / 257) as u8
}

pub fn preview(x: u16) -> u8 {
    exact(x)
}
EOF
cat > pkg/src/other.mkt <<'EOF'
pub fn same(x: u8) -> u8 { x }
EOF
cat > pkg/src/other.spec.mkt <<'EOF'
pub fn same(x: u8) -> u8
    ensures result == x;

example same(1) admits 1;
example same(1) forbids 2;
EOF
cat > pkg/src/tone.spec.mkt <<'EOF'
/// Round a 16-bit channel to the nearest 8-bit level.
pub spec fn level(x: int) -> int {
    (x + 128) / 257
}

pub fn exact(x: u16) -> u8
    ensures result == level(x as int);

/// Allow up to one output level of error in either direction.
pub fn preview(x: u16) -> u8
    ensures result <= level(x as int) + 1
    ensures level(x as int) <= result + 1;

example exact(0) admits 0;
example exact(129) admits 1;
example exact(129) forbids 0;
example exact(65535) admits 255;

example preview(129) admits 0;
example preview(129) admits 1;
example preview(129) forbids 3;
example preview(65535) admits 255;
example preview(65535) forbids 253;
EOF
printf 'keep' > taken/learn.json
printf 'a file\n' > file
ln -s missing gone
ln -s pkg/src into
ln -s pkg inroot
chmod 555 closed
