use super::*;
use makoto_core::TypeId;
use makoto_validate::build::ProgramBuilder;

#[test]
fn recursive_box_layout_is_independent_of_the_first_type_requested() {
    let node = Ty::Struct(TypeId(0));
    let owner = Ty::Box(Box::new(node.clone()));
    let next = Ty::Option(Box::new(owner.clone()));
    let mut builder = ProgramBuilder::new("history");
    builder.add_struct("main", "Node", &[("rest", next.clone())], false);
    let p = builder.finish();
    let mut expected = Layout::new(&p);
    expected.name(&node, Span::DUMMY).unwrap();
    for root in [&owner, &next] {
        let mut layout = Layout::new(&p);
        assert_eq!(layout.name(root, Span::DUMMY).unwrap(), "mk_box_mk_s0");
        assert_eq!(layout.name(&node, Span::DUMMY).unwrap(), "mk_s0");
        assert_eq!(layout.definitions, expected.definitions);
    }
}

#[test]
fn a_recursive_value_member_still_requires_a_complete_type() {
    let node = Ty::Struct(TypeId(0));
    let owner = Ty::Box(Box::new(node.clone()));
    let mut builder = ProgramBuilder::new("bad_history");
    builder.add_struct("main", "Node", &[("rest", node)], false);
    let p = builder.finish();
    assert!(Layout::new(&p).name(&owner, Span::DUMMY).is_err());
}
