# `bundle export`, and `bundle verify` of what it must refuse. compiled.sh
# has the bundles that are sound.
. "$tests/lib.sh"
profile=makoto-linear/3
publish leaf 1.0.0 leaf
publish root 1.0.0 root leaf=../leaf
catalog repos/sources.toml root-1.0.0 leaf-1.0.0
mkdir control
cd control
run bundle export ../out
json fetch --catalog ../repos/sources.toml --root root
run bundle export ../out
tree ../out
run bundle export ../out
json bundle export ../again
run bundle export ../no/parent
run bundle export objects/inside
file '../a file' text
run bundle export '../a file'
cd ..
mkdir empty copies
cd empty
run bundle verify ../out --expect-source-lock "sha256:$(printf '%064d' 0)"
json bundle verify ../out --expect-source-lock "sha256:$(printf '%064d' 0)"
run bundle verify ../absent
run bundle verify ../control
run bundle verify ../repos
note 'Bundles that were changed'
copies=0
change() { # TEXT_OF_THE_CHANGE COMMAND ...
    note "$1"
    shift
    copies=$((copies+1))
    cp -R ../out "../copies/$copies"
    (cd "../copies/$copies" && "$@")
    run bundle verify "../copies/$copies"
}
leaf=$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/leaf-1.0.0")
change 'other documentation' file "objects/$leaf/README" changed
change 'an extra file' file "objects/$leaf/extra" text
change 'a missing file' rm "objects/$leaf/README"
change 'a missing package' mv "objects/$leaf" ../../moved
change 'an executable file' chmod +x "objects/$leaf/README"
change 'a link' ln -s README "objects/$leaf/link"
change 'an extra package' mkdir "objects/$(printf '%064d' 1)"
change 'no lock' rm Kamotsu.sources.lock
change 'a lock with a comment' sh -c 'echo "# text" >> Kamotsu.sources.lock'
change 'another edge' sh -c 'sed "s|\.\./leaf|../root|" Kamotsu.sources.lock > ../new && mv ../new Kamotsu.sources.lock'
