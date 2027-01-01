# `update` beside the certificates of `compat` for two releases that a
# maintainer has pinned. A certificate labels exactly the pair of closures that
# it is for. The cases are those of the Rust tests (compat_labels) at revision
# ffcb95ce7.
# shellcheck disable=SC2046
. "$tests/lib.sh"
. "$tests/orders.sh"
certs=../certificates
# A release of leaf with a function, its contract and examples.
valued() { # VERSION COMMENT [DEPENDENCY ...]
    number=$1 comment=$2
    shift 2
    put leaf "$number" "$@"
    file "$repos/leaf/src/leaf.mkt" "${comment}pub fn value() -> u8 { 1 }"
    file "$repos/leaf/src/leaf.spec.mkt" 'pub fn value() -> u8 ensures result == 1;
example value() == 1;
example value() != 9;'
    commit leaf "$number"
}
project() { # DEPENDENCY ...
    package app app app "$@"
    cd app
    json fetch $(reviewed $index)
}
control() { # DIRECTORY VERSION [ARGUMENT ...]
    mkdir -p "../controls/$1"
    at=$(pwd) name=$1 number=$2
    shift 2
    cd "../controls/$name"
    json fetch --root leaf --version "=$number" $(reviewed ../../up/index.toml) "$@"
    cd "$at"
}
certify() { # FROM TO
    json compat --from "../controls/$1" --to "../controls/$2" --subject leaf --cert-dir $certs
    from=$(member from) to=$(member to)
    from=${from#sha256:} to=${to#sha256:}
}
preview() { json update "$@" $(reviewed $index) --preview; proposal=$(member proposal_digest); }
apply() { json update "$@" $(reviewed $index) --apply "$proposal"; }
human() { run update "$@" $(reviewed $index) --preview; }
# A field of the first row of the last record.
row() { sed -n "s/.*\"compatibility\":\\[{[^}]*\"$1\":\"sha256:\\([0-9a-f]*\\)\".*/\\1/p" "$log/$step.out"; }

begin actual 'A pair with a certificate, one that breaks, and one without'
valued 1.0.0 ''
put other 1.0.0
offer leaf-1.0.0 other-1.0.0
project leaf@^1 other@^1
valued 1.1.0 '// The same function.
'
put leaf 1.2.0
put other 1.1.0
offer leaf-1.0.0 leaf-1.1.0 leaf-1.2.0 other-1.0.0 other-1.1.0
control one 1.0.0
control same 1.1.0
control broken 1.2.0
certify one broken
certify one same
note 'Nothing is in the default directory'
preview leaf --pin leaf=1.1.0
note 'The root asks for certificates'
file Kotowari.toml '[policy]
[updates]
require_certified = true'
keep
preview leaf --pin leaf=1.2.0 --cert-dir $certs
human leaf --pin leaf=1.2.0 --cert-dir $certs
apply leaf --pin leaf=1.2.0 --cert-dir $certs
kept
preview leaf other --pin leaf=1.2.0 --cert-dir $certs
apply leaf other --pin leaf=1.2.0 --cert-dir $certs
run update leaf other $(reviewed $index) --apply "$proposal" --pin leaf=1.2.0 --cert-dir $certs
kept
preview leaf --pin leaf=1.1.0 --cert-dir $certs
human leaf --pin leaf=1.1.0 --cert-dir $certs
note 'The certificate is gone between the preview and the update'
mv "$certs/$from/$to" ../aside
apply leaf --pin leaf=1.1.0 --cert-dir $certs
kept
mv ../aside "$certs/$from/$to"
apply leaf --pin leaf=1.1.0 --cert-dir $certs
json fetch

begin transitive 'A certificate of the same releases with another dependency'
put base 1.0.0
valued 1.0.0 '' base@^1
offer base-1.0.0 leaf-1.0.0
project leaf@^1
put base 1.1.0
valued 1.1.0 '// The same function.
' base@^1
offer base-1.0.0 base-1.1.0 leaf-1.0.0 leaf-1.1.0
control old 1.0.0
control new 1.1.0
certify old new
preview leaf --cert-dir $certs
of=$(row from) into=$(row to)
[ "$of" != "$from" ] && [ "$into" != "$to" ] && note 'Both closures of the row are others'
note 'Its copy in the directory of the row'
mkdir -p "$certs/$of"
cp -R "$certs/$from/$to" "$certs/$of/$into"
preview leaf --cert-dir $certs
note 'The certificate of the row'
rm -rf "${certs:?}/${of:?}"
control held 1.0.0 --pin base=1.0.0
control next 1.1.0 --pin base=1.0.0
certify held next
[ "$of" = "$from" ] && [ "$into" = "$to" ] && note 'Both closures are those of the row'
preview leaf --cert-dir $certs
