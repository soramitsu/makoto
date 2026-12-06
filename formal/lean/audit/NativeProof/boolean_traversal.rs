// Included beside Lowering::term in the audit binary. Preload three free
// propositions so each tree starts with the same nonconstant roots.
pub(super) fn observe(make_term: impl FnOnce(&[ukehi::term::Bv; 3]) -> Term) -> serde_json::Value {
    use serde_json::json;
    use ukehi::term::Bv;

    let vars = ["p", "q", "r"].map(Bv::new);
    let mut lower = Lowering {
        width: vars.len() + 1,
        bound: vars
            .iter()
            .enumerate()
            .map(|(i, v)| (v.id, (i, Sort::Prop)))
            .collect(),
        locals: BTreeMap::new(),
        columns: BTreeMap::new(),
        length_facts: Vec::new(),
        formulas: Vec::new(),
        interned: HashMap::new(),
        terms: 0,
    };
    for (i, var) in vars.iter().enumerate() {
        assert_eq!(lower.term(&var.var(), 0).unwrap().prop().unwrap(), i);
    }
    let root = lower.term(&make_term(&vars), 0).unwrap().prop().unwrap();
    let nodes: Vec<_> = lower
        .formulas
        .iter()
        .map(|node| match node {
            Formula::Constant(b) => json!(["literal", b]),
            Formula::Nonnegative(row) => json!(["atom", row]),
            Formula::Not(i) => json!(["neg", i]),
            Formula::And(i, j) => json!(["conj", i, j]),
            Formula::Or(i, j) => json!(["disj", i, j]),
            Formula::Iff(i, j) => json!(["equiv", i, j]),
        })
        .collect();
    json!([nodes, root])
}
