# `registry digest` and `registry diff`.
. "$tests/lib.sh"
entry() { # NAME VERSION DIGIT
    printf '\n[[packages]]\nname = "%s"\nversion = "%s"\nurl = "https://github.com/example/%s.git"\nrevision = "%s"\nsha256 = "%s"\n' \
        "$1" "$2" "$1" "$(printf '%040d' "$3")" "$(printf '%064d' "$3")"
}
{ printf 'format = 1\nregistry = "example"\n'; entry a 1.0.0 1; entry a 1.1.0 2; entry b 0.1.0 3; } > one.toml
{ printf 'registry = "example"\nformat = 1\n# order and comments do not matter\n'; entry b 0.1.0 3; entry a 1.1.0 2; entry a 1.0.0 1; } > same.toml
{ printf 'format = 1\nregistry = "example"\n'; entry a 1.0.0 1; entry a 1.1.0 5; entry c 2.0.0-rc.1 4; } > two.toml
{ printf 'format = 1\nregistry = "other"\n'; entry a 1.0.0 1; } > other.toml
printf 'format = 1\nregistry = "example"\n' > empty.toml
for name in one same two other empty; do run registry digest "$name.toml"; json registry digest "$name.toml"; done
run registry diff one.toml same.toml
json registry diff one.toml same.toml
run registry diff one.toml two.toml
json registry diff one.toml two.toml
run registry diff empty.toml one.toml
json registry diff one.toml empty.toml
run registry diff one.toml other.toml
json registry diff one.toml other.toml
note 'Files that are no index'
bad() { # TEXT
    printf '%b' "$1" > bad.toml
    run registry digest bad.toml
}
good=$(cat empty.toml)
bad ''
bad 'format = 2\nregistry = "example"\n'
bad 'registry = "example"\n'
bad 'format = 1\nregistry = "Example!"\n'
bad 'format = 1\nregistry = "example"\nextra = 1\n'
bad 'format = 1\nregistry = "example"\n[[packages]]\nname = "a"\n'
bad "$good$(entry a 1.0.0 1)$(entry a 1.0.0 2)\n"
bad "$good$(entry a 1.0 1)\n"
bad "$good$(entry a 01.0.0 1)\n"
bad "$good$(entry 9a 1.0.0 1)\n"
bad "$good$(entry a 1.0.0 1 | sed 's/github.com/example.com/')\n"
bad "$good$(entry a 1.0.0 1 | sed 's/https/http/')\n"
bad "$good$(entry a 1.0.0 1 | sed 's/revision = "0/revision = "/')\n"
bad "$good$(entry a 1.0.0 1 | sed 's/sha256 = "0/sha256 = "G/')\n"
bad "$good$(entry a 1.0.0 1)\nyanked = true\n"
bad 'format = 1\nregistry = "example\n'
bad 'format = 1\nregistry = "\0377"\n'
run registry digest absent.toml
json registry digest absent.toml
mkdir directory
run registry digest directory
ln -s one.toml link.toml
run registry digest link.toml
run registry diff one.toml absent.toml
json registry diff bad.toml one.toml
tree .
