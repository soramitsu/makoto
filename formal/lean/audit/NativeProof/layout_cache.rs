// Appended to the interpreter's layout.rs in a disposable translation unit.
// The production map remains private. No synthetic type enters code generation.
use makoto_core::{EnumDef, FieldDef, IntTy, QName, RefineDef, StructDef};

fn add_record(p: &mut Program, name: &str, fields: Vec<Ty>) -> TypeId {
    let id = TypeId(p.types.len().try_into().unwrap());
    p.types.push(TypeDef::Struct(StructDef {
        name: QName::new("layout_audit", name),
        fields: fields
            .into_iter()
            .enumerate()
            .map(|(i, ty)| FieldDef {
                name: format!("f{i}"),
                ty,
            })
            .collect(),
        copy: false,
        linear: false,
        origin: None,
        span: p.fns[0].span,
    }));
    id
}

fn pair(layout: Option<Layout>) -> Option<(u64, u64)> {
    layout.map(|l| (l.size, l.align))
}

fn snapshot(cache: &Layouts) -> BTreeMap<TypeId, Option<(u64, u64)>> {
    cache
        .0
        .iter()
        .map(|(&id, &layout)| (id, pair(layout)))
        .collect()
}

fn check_orders(p: &Program) {
    let mut cold = BTreeMap::new();
    let mut queries = Vec::new();
    for (i, ty) in p.types.iter().enumerate() {
        let id = TypeId(i.try_into().unwrap());
        let t = match ty {
            TypeDef::Struct(_) => Ty::Struct(id),
            TypeDef::Enum(_) => Ty::Enum(id),
            TypeDef::Refine(_) => Ty::Refined(id),
        };
        let mut cache = Layouts::default();
        let value = pair(cache.layout(p, &t));
        assert_eq!(snapshot(&cache)[&id], value);
        cold.insert(id, value);
        queries.push((id, t));
    }
    for reverse in [false, true] {
        let mut warm = Layouts::default();
        if reverse {
            queries.reverse();
        }
        for (id, t) in queries
            .iter()
            .zip(queries.iter().rev())
            .flat_map(|(a, b)| [a, b])
        {
            let before = snapshot(&warm);
            assert_eq!(pair(warm.layout(p, t)), cold[id]);
            let after = snapshot(&warm);
            assert_eq!(after[id], cold[id]);
            for (key, value) in before {
                assert_eq!(after[&key], value);
            }
            for (key, value) in after {
                assert_eq!(cold[&key], value);
            }
        }
        assert_eq!(snapshot(&warm), cold);
    }
}

fn main() {
    let raw = std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let mut p: Program = serde_json::from_slice(&raw).unwrap();
    assert_eq!(p.to_canonical_json().unwrap().as_bytes(), raw);
    makoto_validate::validate(&p).unwrap();
    let linked = p.types.len();
    assert_eq!(linked, 14);
    check_orders(&p);

    // LayoutCache.changed_program. Reusing one TypeId across distinct programs
    // deliberately violates the fixed-program assumption.
    let empty = add_record(&mut p, "Empty", vec![]);
    makoto_validate::validate(&p).unwrap();
    let mut other = p.clone();
    other.types[empty.index()] = TypeDef::Enum(EnumDef {
        name: QName::new("layout_audit", "Tag"),
        variants: vec!["A".into(), "B".into()],
        payloads: vec![],
        origin: None,
        span: p.fns[0].span,
    });
    makoto_validate::validate(&other).unwrap();
    let mut stale = Layouts::default();
    assert_eq!(stale.stride(&p, &Ty::Struct(empty)), Some(1));
    assert_eq!(stale.stride(&other, &Ty::Enum(empty)), Some(1));
    assert_eq!(Layouts::default().stride(&other, &Ty::Enum(empty)), Some(4));

    let mut field = Ty::Int(IntTy::U128);
    for _ in 0..4 {
        field = Ty::Array(Box::new(field), 65535);
    }
    let huge = add_record(&mut p, "Huge", vec![field]);
    let outer = add_record(&mut p, "Outer", vec![Ty::Struct(huge), Ty::Struct(empty)]);
    let ptr = TypeId(p.types.len().try_into().unwrap());
    p.types.push(TypeDef::Refine(RefineDef {
        name: QName::new("layout_audit", "Pointer"),
        base: Ty::Box(Box::new(Ty::Unit)),
        pred: makoto_validate::build::s_bool(true),
        span: p.fns[0].span,
    }));
    let count = TypeId(p.types.len().try_into().unwrap());
    p.types.push(TypeDef::Refine(RefineDef {
        name: QName::new("layout_audit", "Count"),
        base: Ty::Int(IntTy::U32),
        pred: makoto_validate::build::s_bool(true),
        span: p.fns[0].span,
    }));
    let atomic = Ty::Atomic(Box::new(Ty::Refined(count)));
    add_record(&mut p, "Cell", vec![atomic.clone()]);
    let p = p;
    makoto_validate::validate(&p).unwrap();

    // LayoutCache.refined_atomic visits Count even though its base integer
    // alone is sufficient to compute the same size and alignment.
    let mut cell = Layouts::default();
    assert_eq!(pair(cell.layout(&p, &atomic)), Some((4, 4)));
    assert_eq!(snapshot(&cell), BTreeMap::from([(count, Some((4, 4)))]));

    // LayoutCache.zero_length and nullable_refinement never visit the payload.
    let mut layouts = Layouts::default();
    let zero = Ty::Array(Box::new(Ty::Struct(huge)), 0);
    let nullable = Ty::Option(Box::new(Ty::Refined(ptr)));
    assert_eq!(layouts.stride(&p, &zero), Some(1));
    assert_eq!(layouts.stride(&p, &nullable), Some(8));
    assert!(layouts.0.is_empty());

    // LayoutCache.short_circuit must cache both failures and skip Empty.
    assert_eq!(layouts.stride(&p, &Ty::Struct(outer)), None);
    assert_eq!(
        snapshot(&layouts),
        BTreeMap::from([(huge, None), (outer, None)])
    );
    check_orders(&p);
    println!("Checked five private layout-cache controls and two interleaved orders on {linked} linked and {} extended declarations.", p.types.len());
}
