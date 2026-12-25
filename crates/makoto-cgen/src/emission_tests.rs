mod accumulators;
mod bit_width;
mod boolean;
mod bounded_ceil;
mod bounded_counter;
mod bounded_product;
mod byte_match;
mod checked_add;
mod checked_scale;
mod cleared_inline;
mod core02;
mod crc;
mod extra_reads;
mod identity;
mod lexicographic;
mod loops;
mod lowering;
mod optimizations;
mod ordered_ranges;
mod predicate;
mod reductions;
mod rust_inline;
mod saturating;
mod scalar_order;
mod scalar_select;
mod skipped_faults;
mod cursor_bounds;
mod plain_loops;
mod stream_prefix;
mod window_guards;
mod zero_product;

use makoto_core::{FnId, Program};

pub(super) fn program(source: &str) -> Program {
    let options = makoto_front::Options {
        package: "cgen-tests".into(),
        granted: None,
    };
    makoto_front::check_package(&[("src/main.mkt", source.as_bytes())], &options)
        .unwrap_or_else(|diagnostics| panic!("{diagnostics:?}\n{source}"))
        .program
}

pub(super) fn function(program: &Program, name: &str) -> FnId {
    FnId(
        program
            .fns
            .iter()
            .position(|f| f.name.name == name)
            .unwrap_or_else(|| panic!("missing {name}")) as u32,
    )
}

fn implementation<'a>(c: &'a str, program: &Program, name: &str) -> &'a str {
    let signature = format!(" mk_fn{}(", function(program, name).0);
    let offset = c
        .lines()
        .find(|line| line.contains(&signature) && line.ends_with(" {"))
        .unwrap_or_else(|| panic!("missing definition of {name}"));
    let body = c.split_once(offset).unwrap().1;
    body.split_once("\n}").unwrap().0
}
