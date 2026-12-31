# A standard library package as a release of its own, so that its own policy
# for specifications applies: verified, refused without its capabilities, and
# built again elsewhere from its sources and its lock.
. "$here/lib.sh"
standard() { # MODULE NAME CAPABILITY ...
    module=$1 name=$2
    shift 2
    copy "$root/std/$module" library
    chmod -R u+w library
    policy library/verifier-policy.toml "$@"
    json --package library build --release --unreviewed
    brief
    made=$(released library)
    cd library
    json verify --unreviewed --policy verifier-policy.toml "$made/$name.ofuda" "$made/$name"
    brief
    if [ "$#" -gt 0 ]; then
        json verify --unreviewed "$made/$name.ofuda" "$made/$name"
        brief
    fi
    cd ..
    flat "$made/$name.ofuda" > certificate
    grep '^\.assumptions' certificate | record "$name.ofuda"
    note "$(grep -c '^\.obligations\[[0-9]*\]\.id ' certificate) goals, $(grep -c '^\.obligations\[[0-9]*\]\.status "proved"$' certificate) proved, $(grep -c '^\.obligations\[[0-9]*\]\.axioms \[\]$' certificate) without axioms"
    # Every goal has its evidence beside the certificate.
    sed -n 's/^\.obligations\[[0-9]*\]\.evidence "sha256:\(.*\)"$/\1/p' certificate | sort -u > needed
    ls "$made/$name.evidence" | sort > present
    must test -z "$(comm -23 needed present)"
    note 'From the sources and the lock alone'
    copy library again
    json --package again build --locked --release --unreviewed
    brief
    must cmp library/Kamotsu.lock again/Kamotsu.lock
    must diff -r "$made" "$(released again)"
    note 'The certificate, the library and its evidence are the same'
}
