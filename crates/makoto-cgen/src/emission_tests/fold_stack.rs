//! The child scores, pre-call scalar and later sibling must all survive a spill.
use super::{emit, native, Mode};
use crate::emission_tests::{function, implementation};
use makoto_front::{check_linked_package_as, LanguageProfile, Options};

#[test]
fn deep_borrowed_folds_keep_live_locals_and_the_original_order() {
    let source = br#"
        struct Tree {
            value: u8,
            left: Option<Box<Tree>>,
            right: Option<Box<Tree>>,
        }

        fn score(n: &Tree, fuel: u64) -> u8
            decreases fuel
        {
            if fuel == 0 {return 17u8;}
            let saved = (n.value as u32) + 1;
            let left = match n.left {
                Some(l) => score(&(*l), fuel - 1),
                None => 0u8,
            };
            let right = match n.right {
                Some(r) => score(&(*r), fuel - 1),
                None => 0u8,
            };
            ((saved + 3 * (left as u32) + 5 * (right as u32)) % 251) as u8
        }

        fn repeat(n: &Tree, fuel: u64) -> u8
            decreases fuel
        {
            if fuel == 0 {return n.value;}
            repeat(&n, fuel - 1)
        }
        fn main() {}
    "#;
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", source)],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit(&p, mode);
        let name = format!("mk_fn{}", function(&p, "score").0);
        let body = implementation(&c, &p, "score");
        assert!(body.contains("mk_descend:"));
        assert!(!body.contains(&format!("{name}(")));
        assert!(!implementation(&c, &p, "repeat").contains("mk_descend:"));
        let mut code =
            format!("#define main ignored_main\n{c}\n#undef main\n#define SCORE {name}\n");
        code.push_str(
            r#"
int main(void) {
    const size_t depth = 100001;
    mk_s0 *tree = calloc(2*depth, sizeof(*tree));
    if (!tree) return 1;
    uint32_t expected = 0;
    for (size_t j = depth; j-- > 0;) {
        mk_s0 *leaf = tree + depth + j;
        leaf->f0 = (uint8_t)(j % 53);
        tree[j].f0 = (uint8_t)(j % 101);
        mk_s0 *child = j + 1 == depth ? NULL : tree + j + 1;
        tree[j].f1 = (j & 1) ? leaf : child;
        tree[j].f2 = (j & 1) ? child : leaf;
        uint32_t s = leaf->f0 + 1;
        expected = (tree[j].f0 + 1 + ((j & 1) ? 3*s + 5*expected : 3*expected + 5*s)) % 251;
    }
    int ok = SCORE(tree, UINT64_MAX) == expected
          && SCORE(tree, 0) == 17 && SCORE(tree, 1) == (1 + 8*17);
    free(tree);
    return !ok;
}
"#,
        );
        for sanitizer in [false, true] {
            if cfg!(windows) && sanitizer {
                continue;
            }
            let run = native(&code, &[], sanitizer);
            assert!(
                run.status.success(),
                "{mode:?}, sanitizer={sanitizer}: {}",
                String::from_utf8_lossy(&run.stderr)
            );
        }
    }
}

#[test]
fn streamed_fold_keeps_the_exclusive_vector_across_growth_and_spills() {
    let source = br#"
        struct Tree { x: u8, left: Option<Box<Tree>>, right: Option<Box<Tree>> }

        fn write(n: &Tree, fuel: u64, out: &mut Vec<[u8; 2]>) -> bool
            uses alloc
            decreases fuel
        {
            if fuel == 0 {return false;}
            let row = [n.x, 255u8 - n.x];
            let left = match n.left {
                Some(l) => write(&(*l), fuel - 1, &mut out),
                None => true,
            };
            if !left {return false;}
            let right = match n.right {
                Some(r) => write(&(*r), fuel - 1, &mut out),
                None => true,
            };
            if !right {return false;}
            let reserved = vec_try_reserve(&mut out, 1);
            if !reserved {return false;}
            vec_push(&mut out, row);
            true
        }
        fn gather(n: &Tree) -> Vec<[u8; 2]>
            uses alloc
        {
            let mut out: Vec<[u8; 2]> = vec_new();
            let ok = write(&n, u64::MAX, &mut out);
            if ok {out} else {vec_new()}
        }
        fn main() {}
    "#;
    let p = check_linked_package_as(
        LanguageProfile::V0_2,
        &[("src/main.mkt", source)],
        &Options::default(),
        &[],
    )
    .unwrap()
    .program;
    for mode in [Mode::Checked, Mode::Release] {
        let c = emit(&p, mode);
        let body = implementation(&c, &p, "write");
        assert!(body.contains("mk_descend:"));
        assert!(!body.contains(&format!("mk_fn{}(", function(&p, "write").0)));
        let gather = function(&p, "gather").0;
        let mut source =
            format!("#define main ignored_main\n{c}\n#undef main\n#define GATHER mk_fn{gather}\n");
        source.push_str(
            r#"
int main(void) {
    const size_t depth = 65537;
    mk_s0 *tree = calloc(depth, sizeof(*tree));
    if (!tree) return 1;
    for (size_t j = 0; j < depth; ++j) {
        tree[j].f0 = (uint8_t)(j % 237);
        mk_s0 *child = j + 1 < depth ? tree + j + 1 : NULL;
        if (j & 1) tree[j].f1 = child;
        else tree[j].f2 = child;
    }
    __typeof__(GATHER(tree)) rows = GATHER(tree);
    int ok = rows.len == depth;
    for (size_t j = 0; j < rows.len; ++j) {
        uint8_t x = tree[depth - j - 1].f0;
        ok &= rows.ptr[j].data[0] == x && rows.ptr[j].data[1] == 255 - x;
    }
    free(rows.ptr);
    free(tree);
    return !ok;
}
"#,
        );
        for sanitizer in [false, true] {
            if cfg!(windows) && sanitizer {
                continue;
            }
            let run = native(&source, &[], sanitizer);
            assert!(
                run.status.success(),
                "{mode:?}, sanitizer={sanitizer}: {}",
                String::from_utf8_lossy(&run.stderr)
            );
        }
    }
}
