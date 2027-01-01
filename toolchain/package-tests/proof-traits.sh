# The contract of a method that is weaker than the one of its trait: the goal
# that connects them is replayed from its evidence.
. "$here/lib-proof.sh"
name=s2_07_impl_requires_stronger
copy "$fixtures/services/$name" traits
once traits/src/main.mkt 'requires scale <= 10 // <- impl_contract' 'requires scale <= 1000'
native_release traits $name
without_weights 'main::<main::Gauge as main::Meter>::reading#d.impl_contract.1'
