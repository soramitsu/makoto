// Compile the interpreter's actual layout calculation against the same
// makoto_core library used by the validated source and both C emitters.
#[path = "../../../../crates/makoto-interp/src/layout.rs"]
mod layout;

use makoto_cgen::{emit_c, Mode};
use makoto_core::{FieldDef, IntTy, Program, QName, StructDef, Ty, TypeDef, TypeId};
use makoto_front::{check_linked_package_as, source_map, LanguageProfile, Options};
use std::{env, fs, path::Path};

fn build(path: &Path, out: &Path) {
    let input = fs::read(path).unwrap();
    let files = [("src/main.mkt", input.as_slice())];
    let opts = Options {
        package: "layouts".into(),
        granted: None,
    };
    let checked = check_linked_package_as(LanguageProfile::V0_2, &files, &opts, &[])
        .unwrap_or_else(|ds| panic!("{}", ds.render(&source_map(&files))));
    let p = &checked.program;
    makoto_validate::validate(p).unwrap();
    fs::write(out.join("core.json"), p.to_canonical_json().unwrap()).unwrap();
    for (file, mode) in [("checked.c", Mode::Checked), ("release.c", Mode::Release)] {
        fs::write(out.join(file), emit_c(p, mode).unwrap()).unwrap();
    }
}

// For any complete T, sizeof(struct { u8 tag; T value; }) - sizeof(T)
// gives its alignment under the assumed aggregate ABI. Observe this
// using stride alone, with no public access to the interpreter's cache.
fn probe(core: &Path, elements: &Path, emitted: &Path) {
    let raw = fs::read(core).unwrap();
    let mut p: Program = serde_json::from_slice(&raw).unwrap();
    assert_eq!(p.to_canonical_json().unwrap().as_bytes(), raw);
    makoto_validate::validate(&p).unwrap();
    assert_eq!(
        emit_c(&p, Mode::Release).unwrap().as_bytes(),
        fs::read(emitted).unwrap(),
        "C input differs from the validated Core emission"
    );
    let types: Vec<Ty> = serde_json::from_slice(&fs::read(elements).unwrap()).unwrap();
    // Build every synthetic wrapper before the first cache lookup. The
    // extended type table is fixed for the lifetime of all cached results.
    let first = p.types.len();
    for ty in &types {
        let id = TypeId(p.types.len().try_into().unwrap());
        p.types.push(TypeDef::Struct(StructDef {
            name: QName::new("layout_audit", format!("Wrap{}", id.0)),
            fields: vec![
                FieldDef {
                    name: "tag".into(),
                    ty: Ty::Int(IntTy::U8),
                },
                FieldDef {
                    name: "value".into(),
                    ty: ty.clone(),
                },
            ],
            copy: false,
            linear: false,
            origin: None,
            span: p.fns[0].span,
        }));
    }
    let p = p;
    makoto_validate::validate(&p).unwrap();
    let mut layouts = layout::Layouts::default();
    let mut results = Vec::new();
    for (i, ty) in types.iter().enumerate() {
        let id = TypeId((first + i).try_into().unwrap());
        let size = layouts.stride(&p, ty).unwrap();
        assert_eq!(layout::Layouts::default().stride(&p, ty), Some(size));
        let wrapped = layouts.stride(&p, &Ty::Struct(id)).unwrap();
        results.push((size, wrapped.checked_sub(size).unwrap()));
    }
    println!("{}", serde_json::to_string(&results).unwrap());
}

fn main() {
    let args: Vec<_> = env::args_os().collect();
    let (input, out) = (Path::new(&args[2]), Path::new(&args[3]));
    match args[1].to_str().unwrap() {
        "build" => build(input, out),
        "probe" => probe(input, out, Path::new(&args[4])),
        _ => panic!("expected build or probe"),
    }
}
