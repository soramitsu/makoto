# Insertion and removal at different keys of a map, and reading across the
# joint of two sequences, each with evidence of its own kind. Then the same
# with equal keys, without the premise, and with another index.
. "$here/lib-linked.sh"
source=$fixtures/collection_updates.mkt
released_history updates "$source"
for lemma in commute overwrite absent; do zero_weights updates "history::$lemma#d.lemma.1" makoto-linear/4-map-updates/1 direct; done
zero_weights updates 'history::right#d.lemma.1' makoto-linear/4-record-concat/1 contextual
edited() { # NAME TEXT NEW_TEXT
    note "$2 becomes $3"
    cp "$source" changed
    once changed "$2" "$3"
    stays_open "$1" changed
}
edited commute 'k != q' 'k == q'
edited absent '!m.contains_key(k)' 'm.contains_key(k)'
edited right '== ys[j]' '== ys[0]'
