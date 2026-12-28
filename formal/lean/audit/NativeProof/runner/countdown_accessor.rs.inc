
pub fn countdown_audit_definition(p: &makoto_core::Program, i: usize)
    -> (Vec<term::Bv>, term::Term) {
    let d = defs::definition(p, &p.spec_fns[i]).unwrap();
    (d.params.into_iter().map(|(b,_,_)| b).collect(), d.body)
}
