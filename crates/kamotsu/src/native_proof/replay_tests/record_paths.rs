//! Exercise the emitted return paths, including the failed branch of a checked
//! addition and the guard on a callee's postcondition.
use super::super::linear4::prepare_record_paths;
use super::linear4::generate_02;
use super::*;

const DEPTH: &str = r#"
struct Link { rank: u64, next: Option<Box<Link>> }
    invariant |p| match p.next { Some(q) => q.rank < p.rank, None => true, }

spec fn height(input: Option<Box<Link>>) -> int {
    match input { Some(t) => t.rank + 1, None => 0, }
}

fn test(u: &Option<Box<Link>>) -> Result<u64, AllocError>
    ensures is_ok(result) ==> unwrap_spec(result) == height(u)
{
    match u {
        Some(n) => {
            if (*n).rank == u64::MAX { Err(AllocError) } else { Ok((*n).rank + 1) }
        }
        None => Ok(0),
    }
}
fn main() {}
"#;

const COPY: &str = r#"
fn append(v: &mut Vec<u8>, b: u8) -> Result<(), AllocError>
    uses alloc
    ensures is_ok(result) ==> v@ == old(v)@.push(b)
    ensures is_err(result) ==> v@ == old(v)@
{
    let reserved = vec_try_reserve(&mut v, 1);
    if !reserved { return Err(AllocError); }
    vec_push(&mut v, b);
    Ok(())
}
fn test(b: &[u8]) -> Result<Vec<u8>, AllocError>
    uses alloc
    ensures is_ok(result) ==> unwrap_spec(result)@ == b@
{
    let mut v: Vec<u8> = vec_new();
    for i in 0..b.len()
        invariant v@ == b@.subrange(0, i)
    {
        append(&mut v, b[i])?;
    }
    Ok(v)
}
fn main() {}
"#;

fn target(g: &Generated, suffix: &str) -> usize {
    g.obligations
        .list
        .iter()
        .rposition(|o| o.item == "main::test" && o.id.ends_with(suffix))
        .unwrap()
}

fn accepted(source: &str, suffix: &str) -> Certificate {
    let (g, defs) = generate_02(source);
    let i = target(&g, suffix);
    let b = base(&g, &Digest([7; 32]));
    let outcome = produce(&defs, &g, b, i);
    let Outcome::Accepted { evidence, .. } = &outcome else {
        panic!("{}: {outcome:?}", g.obligations.list[i].id);
    };
    let decode = || serde_json::from_slice::<Certificate>(evidence).unwrap();
    let cert = decode();
    assert_eq!(cert.profile, RECORD_PATHS);
    assert!(cert.prepared);
    assert!(matches!(
        replay(&defs, &g, b, i, evidence),
        Outcome::Accepted { .. }
    ));
    let mut changed = decode();
    changed.weights.push(vec![1]);
    rejected(&g, &defs, i, &changed);
    let mut changed = decode();
    changed.prepared = false;
    rejected(&g, &defs, i, &changed);
    let mut changed = decode();
    changed.profile = "makoto-linear/4-record-paths/2".into();
    rejected(&g, &defs, i, &changed);
    cert
}

fn rejects_rebound(source: &str, suffix: &str, cert: &Certificate) {
    let (g, defs) = generate_02(source);
    let i = target(&g, suffix);
    let mut changed: Certificate = serde_json::from_slice(&cert.encode().unwrap()).unwrap();
    changed.base = base(&g, &Digest([7; 32]));
    changed.id = g.obligations.list[i].id.clone();
    changed.goal = g.bundle.goal_names[i].digest;
    assert!(prepare_record_paths(&g.obligations.list[i].goal, &defs).is_err());
    rejected(&g, &defs, i, &changed);
    assert!(matches!(
        produce(&defs, &g, changed.base, i),
        Outcome::Open { .. }
    ));
}

#[test]
fn both_option_arms_and_the_actual_observer_determine_the_return_value() {
    let suffix = ".postcondition.1";
    let cert = accepted(DEPTH, suffix);
    for changed in [
        DEPTH.replace("Ok(0)", "Ok(1)"),
        DEPTH.replace("Ok((*n).rank + 1)", "Ok((*n).rank)"),
        DEPTH.replace("t.rank + 1", "t.rank + 2"),
    ] {
        rejects_rebound(&changed, suffix, &cert);
    }
}

#[test]
fn a_success_guarded_append_preserves_the_exact_prefix() {
    let entry = accepted(COPY, ".invariant_entry.2");
    rejects_rebound(
        &COPY.replace("subrange(0, i)", "subrange(0, i + 1)"),
        ".invariant_entry.2",
        &entry,
    );
    let suffix = ".invariant_preserved.2";
    let cert = accepted(COPY, suffix);
    for changed in [
        COPY.replace("b[i]", "0"),
        COPY.replace("is_ok(result) ==> v@", "is_err(result) ==> v@"),
    ] {
        rejects_rebound(&changed, suffix, &cert);
    }
    let post = accepted(COPY, ".postcondition.1");
    rejects_rebound(
        &COPY.replace("== b@\n", "== b@.push(0)\n"),
        ".postcondition.1",
        &post,
    );
}

const LINK: &str = r#"
struct Link { rank: u64, next: Option<Box<Link>> }
    invariant |p| match p.next { Some(q) => q.rank < p.rank, None => true, }
struct List { size: u64, head: Option<Box<Link>> }

spec fn height(input: Option<Box<Link>>) -> int {
    match input { Some(t) => t.rank + 1, None => 0, }
}
fn test(s: &mut List, b: Box<Link>)
    requires b.next == None && b.rank == height(s.head)
{
    let mut node: Box<Link> = b;
    let tail: Option<Box<Link>> = mem_replace(&mut s.head, None);
    (*node).next = tail;
    s.head = Some(node);
}
fn main() {}
"#;

#[test]
fn writing_a_recursive_field_requires_strict_growth_at_the_new_edge() {
    let suffix = "#s5.refinement.1";
    let cert = accepted(LINK, suffix);
    rejects_rebound(&LINK.replace("t.rank + 1", "t.rank + 0"), suffix, &cert);
}

fn prepares_post(source: &str) -> bool {
    let (g, defs) = generate_02(source);
    let i = target(&g, ".postcondition.1");
    prepare_record_paths(&g.obligations.list[i].goal, &defs).is_ok()
}

#[test]
fn the_prefix_step_needs_both_bounds_on_the_read() {
    let source = r#"
fn test(b: &Vec<u8>, i: i64)
    requires 0 <= i && i < b.len()
    ensures b@.subrange(0, i).push(b[i]) == b@.subrange(0, i + 1)
{}
fn main() {}
"#;
    assert!(prepares_post(source));
    assert!(!prepares_post(&source.replace("0 <= i && ", "")));
    assert!(!prepares_post(&source.replace(" && i < b.len()", "")));
    assert!(!prepares_post(&source.replace("b[i]", "b[0]")));
}

#[test]
fn map_domain_membership_uses_the_matching_lookup() {
    let source = r#"
struct Store { key: u64 }
spec fn view(s: Store) -> Map<u64, u64> {
    Map::empty().insert(s.key, s.key)
}
fn test(s: &Store, k: u64, v: Option<u64>)
    requires match v {
        Some(x) => view(s).get(k) == Some(x),
        None => !view(s).contains_key(k),
    }
    ensures match v {
        Some(_) => view(s).contains_key(k),
        None => !view(s).contains_key(k),
    }
{}
fn main() {}
"#;
    assert!(prepares_post(source));
    assert!(!prepares_post(
        &source.replace("Some(_) => view", "Some(_) => !view")
    ));
    assert!(!prepares_post(&source.replace("get(k)", "get(s.key)")));
}

fn prepares_lemma(source: &str) -> bool {
    let (g, defs) = generate_02(source);
    let i = target(&g, ".lemma.1");
    prepare_record_paths(&g.obligations.list[i].goal, &defs).is_ok()
}

#[test]
fn empty_map_uses_its_declared_value_carrier() {
    let source = r#"
lemma test(k: Seq<u8>)
    ensures Map::empty::<Seq<u8>, int>().get(k) == None
        && !Map::empty::<Seq<u8>, int>().contains_key(k)
{}
fn main() {}
"#;
    assert!(prepares_lemma(source));
    assert!(!prepares_lemma(&source.replace("== None", "== Some(0)")));
    assert!(!prepares_lemma(&source.replace("!Map", "Map")));
}

fn map_lemma(requires: &str, claim: &str) -> bool {
    prepares_lemma(&format!(
        "lemma test(m: Map<Seq<u8>, Seq<u8>>, key: Seq<u8>, k: Seq<u8>, v: Seq<u8>)\n    {requires}\n    ensures {claim}\n{{}}\nfn main() {{}}"
    ))
}

#[test]
fn updated_maps_use_only_established_key_comparisons() {
    for claim in [
        "m.insert(k, v).get(key) == m.get(key)",
        "m.remove(k).get(key) == m.get(key)",
    ] {
        assert!(map_lemma("requires key != k", claim));
        assert!(map_lemma("requires !(k == key)", claim));
        assert!(!map_lemma("", claim));
        assert!(!map_lemma("requires k != v", claim));
        assert!(!map_lemma("requires k == v ==> k != key", claim));
        assert!(!map_lemma("requires k == key", claim));
    }
    for claim in [
        "m.insert(k, v).get(key) == Some(v)",
        "m.insert(k, v).contains_key(key)",
        "m.remove(k).get(key) == None",
        "!m.remove(k).contains_key(key)",
    ] {
        assert!(map_lemma("requires k == key", claim));
        assert!(!map_lemma("requires k != key", claim));
        assert!(!map_lemma("", claim));
    }
    let absent = "!m.insert(k, v).contains_key(key)";
    assert!(map_lemma(
        "requires k != key && !m.contains_key(key)",
        absent
    ));
    assert!(!map_lemma("requires !m.contains_key(key)", absent));
}

const BUCKETS: &str = r#"
struct Table { buckets: [Vec<u8>; 2] }

fn test(v: Vec<u8>) -> Table
    ensures result.buckets[1].len() == 0
{
    Table { buckets: [v, vec_new()] }
}
fn main() {}
"#;

#[test]
fn literal_bucket_reads_respect_position_and_the_original_vector() {
    let suffix = ".postcondition.1";
    let cert = accepted(BUCKETS, suffix);
    for wrong in [
        BUCKETS.replace("buckets[1]", "buckets[0]"),
        BUCKETS.replace("[v, vec_new()]", "[vec_new(), v]"),
        BUCKETS.replace("len() == 0", "len() == 1"),
    ] {
        rejects_rebound(&wrong, suffix, &cert);
    }
}

#[test]
fn literal_bucket_reads_refuse_invalid_indices() {
    use ukehi::term::{app, eq, int, Carrier, Term};
    let (g, defs) = generate_02(BUCKETS);
    let mut goal = g.obligations.list[target(&g, ".postcondition.1")]
        .goal
        .clone();
    goal.hyps.clear();
    let mut checks = |index: i128| {
        let read = app(
            Term::Const("Makoto.Seq.get"),
            vec![Term::ListLit(Carrier::Int, vec![int(8)]), int(index)],
        );
        goal.claim = eq(read, int(8));
        prepare_record_paths(&goal, &defs).is_ok()
    };
    assert!(checks(0));
    for index in [-1, 1, i128::MAX] {
        assert!(!checks(index));
    }
}
