//! Example fixtures for detached linear owners. The source example must
//! construct a single-field wrapper in its defining module. A running task,
//! shared allocation or arbitrary handle is never manufactured here.

use super::*;
use makoto_validate::validate::{is_linear, needs_drop};

const REFUSE: &str = "cannot manufacture a linear resource in an example";

// The POSIX runtime reserves generation zero. In particular 0 and 1
// are not file descriptors: the host accepts only its own generated IDs.
// Do not generalize the two test sentinels to other positive integers.
fn detached(p: &Program, module: &str, s: &StructDef, fields: &[Value]) -> bool {
    let ([field], [value]) = (s.fields.as_slice(), fields) else {
        return false;
    };
    if s.name.module != module {
        return false;
    }
    match (&field.ty, value) {
        (Ty::Option(_), Value::Option(None)) => true,
        (Ty::Int(IntTy::U8), Value::Int(0, IntTy::U8)) => true,
        (Ty::Int(IntTy::I64), Value::Int(0 | 1, IntTy::I64)) => cfg!(unix),
        (Ty::Struct(id), Value::Struct(actual, _)) if id == actual => {
            !is_linear(p, &field.ty) && plain(p, value, true)
        }
        _ => false,
    }
}

// Traverse actual values, never the possibly recursive static type. A
// missing resource inside an Option is distinct from a live resource.
fn plain(p: &Program, v: &Value, fixture: bool) -> bool {
    match v {
        Value::Struct(id, xs) => {
            matches!(p.ty(*id), TypeDef::Struct(s) if !s.linear)
                && xs.iter().all(|x| plain(p, x, fixture))
        }
        Value::Variant(_, _, xs) | Value::Array(xs) | Value::Vec(xs, _) => {
            xs.iter().all(|x| plain(p, x, fixture))
        }
        Value::Option(Some(x)) | Value::Box(x) => plain(p, x, fixture),
        // Output only. A Shared<Mutex<T>> exposes the opaque cell kind
        // under the observation protocol, never the protected contents.
        Value::Shared(x) if !fixture && matches!(x.as_ref(), Value::Mutex(_)) => true,
        Value::Shared(_) | Value::Mutex(_) | Value::Atomic(_) | Value::Task(_) => false,
        // A record nested under a linear wrapper must not hide an
        // encoded host ID either. Plain non-linear results are unrestricted.
        Value::Int(n, _) if fixture => (-1..1 << 24).contains(n),
        Value::Big(..) | Value::BigInt(..) if fixture => false,
        Value::Unit
        | Value::Bool(_)
        | Value::Int(..)
        | Value::Big(..)
        | Value::BigInt(..)
        | Value::Enum(..)
        | Value::Option(None) => true,
    }
}

// With a linear sum, even a field that itself contains an absent
// owner would require a recursive consumer. Refuse that variant before
// generating a harness, so it cannot cause a false native disagreement.
fn supported(p: &Program, module: &str, ty: &Ty, value: &Value) -> bool {
    if !is_linear(p, ty) {
        return plain(p, value, false);
    }
    match (ty, value) {
        (Ty::Struct(id), Value::Struct(actual, fields)) if id == actual => {
            matches!(p.ty(*id), TypeDef::Struct(s) if s.linear && detached(p, module, s, fields))
        }
        (Ty::Option(_), Value::Option(None)) => true,
        (Ty::Enum(id), Value::Variant(actual, k, _) | Value::Enum(actual, k)) if id == actual => {
            matches!(p.ty(*id), TypeDef::Enum(e)
                if (*k as usize) < e.variants.len()
                && e.payload(*k).iter().all(|field| !is_linear(p, field)))
                && plain(p, value, false)
        }
        _ => false,
    }
}

/// Dynamic shape bounds the harness only. Native tags, fields, bytes and
/// mutable referents are still read and compared independently by judge.
pub(super) fn check_observations(p: &Program, ex: &Example, run: &Run) -> Result<(), String> {
    let Outcome::Returned(result) = &run.outcome else {
        return Ok(());
    };
    let f = p.func(ex.callee);
    let outputs = f
        .params
        .iter()
        .zip(&run.referents)
        .filter_map(|(param, value)| {
            value
                .as_ref()
                .map(|v| (&f.locals[param.local.index()].ty, v))
        });
    for (ty, value) in std::iter::once((&f.ret, result)).chain(outputs) {
        if !supported(p, &ex.name.module, ty, value) {
            return Err("cannot observe a live or nested linear resource in an example".into());
        }
    }
    Ok(())
}

impl Gen<'_> {
    /// Only the outer argument may be a linear fixture. The ordinary
    /// value builder continues to refuse all nested linear constructors.
    pub(super) fn argument(
        &mut self,
        out: &mut Block,
        v: &Value,
        ty: &Ty,
        mode: ParamMode,
        module: &str,
        source: &Spec,
    ) -> Result<LocalId, String> {
        let mutable = mode == ParamMode::RefMut;
        if let (Ty::Struct(id), Value::Struct(actual, fields)) = (ty, v) {
            let TypeDef::Struct(s) = self.p.ty(*id) else {
                return Err(REFUSE.into());
            };
            if s.linear {
                if self.observed.is_none()
                    || id != actual
                    || !matches!(&source.kind, SpecKind::Struct(src, fs) if src == id && fs.len() == 1)
                    || !detached(self.p, module, s, fields)
                {
                    return Err(REFUSE.into());
                }
                let x = self.value(out, &fields[0], &s.fields[0].ty, false)?;
                let owner = self.local(ty.clone(), mutable);
                out.push(b::let_(
                    owner,
                    Rvalue::Struct {
                        ty: *id,
                        fields: vec![self.consume(x)],
                    },
                ));
                return Ok(owner);
            }
        }
        // Only loans leave the harness responsible for consuming the
        // storage. By-value inputs such as Some(None) move to the callee.
        // The ordinary builder still refuses nested linear constructors.
        if mode != ParamMode::Value && is_linear(self.p, ty) && !supported(self.p, module, ty, v) {
            return Err(REFUSE.into());
        }
        self.value(out, v, ty, mutable)
    }

    /// Borrowed arguments and results remain owned by the harness. Unpack
    /// a detached wrapper once, then consume its field. A sum containing a
    /// linear owner may only take a non-linear arm. Bind every linear field
    /// before faulting on an unexpected arm, never silently Drop it.
    pub(super) fn finish_owner(&mut self, out: &mut Block, l: LocalId) -> Result<(), String> {
        let ty = self.locals[l.index()].ty.clone();
        if !is_linear(self.p, &ty) {
            if needs_drop(self.p, &ty) {
                out.push(b::drop_(Place::local(l)));
            }
            return Ok(());
        }
        let unsupported = "a linear value needs an explicit consumer";
        if self.observed.is_none() {
            return Err(unsupported.into());
        }
        let arms = match ty {
            Ty::Struct(id) => {
                let TypeDef::Struct(s) = self.p.ty(id) else {
                    return Err(unsupported.into());
                };
                let [field] = s.fields.as_slice() else {
                    return Err(unsupported.into());
                };
                if !s.linear
                    || (is_linear(self.p, &field.ty) && !matches!(&field.ty, Ty::Option(_)))
                {
                    return Err(unsupported.into());
                }
                let part = self.local(field.ty.clone(), false);
                out.push(b::let_(part, Rvalue::Unpack(Operand::Move(l))));
                return self.finish_owner(out, part);
            }
            Ty::Option(payload) => vec![
                SwitchArm {
                    pattern: Pattern::None,
                    body: vec![],
                },
                self.inactive_arm(1, &[*payload]),
            ],
            Ty::Enum(id) => {
                let TypeDef::Enum(e) = self.p.ty(id) else {
                    return Err(unsupported.into());
                };
                (0..e.variants.len() as u32)
                    .map(|k| self.inactive_arm(k, e.payload(k)))
                    .collect()
            }
            _ => return Err(unsupported.into()),
        };
        out.push(stmt(StmtKind::Switch {
            scrutinee: Operand::Move(l),
            arms,
        }));
        Ok(())
    }

    fn inactive_arm(&mut self, variant: u32, fields: &[Ty]) -> SwitchArm {
        let binds: Vec<_> = fields
            .iter()
            .map(|ty| is_linear(self.p, ty).then(|| self.local(ty.clone(), false)))
            .collect();
        let body = if binds.iter().any(Option::is_some) {
            vec![b::unreachable()]
        } else {
            vec![]
        };
        let pattern = if fields.is_empty() {
            Pattern::Variant(variant)
        } else {
            Pattern::Bind { variant, binds }
        };
        SwitchArm { pattern, body }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use makoto_front::{check_linked_package_as, LanguageProfile, Options};
    use makoto_interp::Interpreter;

    fn fixture() -> Program {
        let files: &[(&str, &[u8])] = &[
            ("src/main.mkt", b"mod fixture; fn main() {}"),
            ("src/fixture.mkt", br#"
                pub fn read(g: &Gate, t: &mut Tag, out: &mut [u8; 1]) -> Option<Gate> {
                    out[0] = 9;
                    None
                }
                pub fn err(c: &Connection) -> Result<Gate, u8> { Err(4) }
                pub fn take(s: Socket) -> i64 {
                    let Socket { handle } = s;
                    handle
                }
                pub fn emit(enabled: bool) -> Option<Gate> {
                    if enabled { return Some(Gate { owner: None }); }
                    None
                }
                pub fn nested(arg: Option<Option<Tag>>) -> u8 {
                    match arg {
                        Some(inner) => match inner {
                            Some(tag) => { let Tag { mode } = tag; mode }
                            None => 4,
                        },
                        None => 8,
                    }
                }
                pub fn empty() -> Reply { Reply::Empty }
                pub fn shared_cell(enabled: bool) -> Option<Holder> {
                    if !enabled { return None; }
                    let cell: Option<Shared<Mutex<Count>>> = shared_try_new(Mutex::new(Count { n: 4 }));
                    match cell {
                        Some(c) => Some(Holder { tag: 7, cell: Some(c) }),
                        None => None,
                    }
                }
                pub fn share(enabled: bool) -> Option<Shared<u8>> {
                    if enabled { return shared_try_new(4u8); }
                    None
                }
            "#),
            ("src/fixture.spec.mkt", br#"
                #[linear]
                pub struct Gate { owner: Option<Shared<u8>> }
                #[linear]
                pub struct Tag { mode: u8 }
                #[linear]
                pub struct Connection { io: Option<Tag> }
                #[linear]
                pub struct Socket { handle: i64 }

                pub fn read(g: &Gate, t: &mut Tag, out: &mut [u8; 1]) -> Option<Gate>
                    ensures result == None && out[0] == 9;
                example read(Gate { owner: None }, Tag { mode: 0 } => Tag { mode: 0 }, [2] => [9]) == None;

                pub fn err(c: &Connection) -> Result<Gate, u8>
                    ensures match result { Ok(_) => false, Err(e) => e == 4 };
                example err(Connection { io: None }) == Err(4);

                pub fn take(s: Socket) -> i64 ensures result == s.handle;
                example take(Socket { handle: 16777216 }) == 16777216;

                pub fn emit(enabled: bool) -> Option<Gate>
                    ensures enabled || result == None;
                example emit(false) == None;
                example emit(true) == Some(Gate { owner: None });

                pub fn nested(arg: Option<Option<Tag>>) -> u8
                    ensures arg != Some(None) || result == 4;
                example nested(Some(None)) == 4;
                example nested(Some(Some(Tag { mode: 0 }))) == 0;

                pub enum Reply { Live(Tag), Empty }
                pub fn empty() -> Reply ensures result == Reply::Empty;
                example empty() == Reply::Empty;

                pub fn share(enabled: bool) -> Option<Shared<u8>>
                    uses alloc
                    ensures enabled || result == None;
                example share(false) == None;

                pub struct Count { n: u64 }
                pub struct Holder { tag: u8, cell: Option<Shared<Mutex<Count>>> }
                pub fn shared_cell(enabled: bool) -> Option<Holder>
                    uses alloc
                    ensures match result {
                        Some(h) => enabled && h.tag == 7 && match h.cell { Some(_) => true, None => false },
                        None => true,
                    };
                example shared_cell(true) admits None;
                example shared_cell(true) forbids Some(Holder { tag: 7, cell: None });
                example shared_cell(false) == None;
            "#),
        ];
        check_linked_package_as(LanguageProfile::V0_2, files, &Options::default(), &[])
            .unwrap()
            .program
    }

    fn execute(p: &mut Program, case: Func) -> Run {
        let ids = insert_cases(p, vec![case]);
        makoto_validate::validate(p).unwrap();
        makoto_cgen::emit_test_suite(p, &ids).unwrap();
        Interpreter::new(p)
            .unwrap()
            .run_function(ids[0], &[], &[], &mut Vec::new())
            .unwrap()
    }

    #[test]
    fn detached_loans_are_consumed_after_observing_all_mutable_state() {
        let p = fixture();
        let reports = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut Vec::new())
            .unwrap();
        for (index, wanted) in [(0, "None ref0={0} ref1=[9]"), (1, "v1(4)")] {
            let report = &reports.examples[index];
            assert!(report.passed(), "{report:?}");
            let mut suite = p.clone();
            let (case, observed) = observed_example_harness(
                &mut suite,
                &p.examples[index],
                &report.inputs,
                report.run.as_ref(),
            )
            .unwrap();
            if index == 0 {
                assert_eq!(observed, [1, 2]);
            }
            let run = execute(&mut suite, case);
            assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
            assert!(run.conformance.is_empty());
            assert_eq!(
                run.output,
                format!("\n#makoto-observations result={wanted}").as_bytes()
            );
        }
    }

    #[test]
    fn refuses_foreign_or_implicit_construction_active_owners_and_possible_handles() {
        let p = fixture();
        let reports = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut Vec::new())
            .unwrap();
        let mut suite = p.clone();
        let mut refuse = |index: usize, ex: &Example| {
            let report = &reports.examples[index];
            assert!(
                observed_example_harness(&mut suite, ex, &report.inputs, report.run.as_ref())
                    .is_err()
            );
            assert_eq!(suite, p);
        };
        let mut foreign = p.examples[1].clone();
        foreign.name.module = "client".into();
        refuse(1, &foreign);
        let mut synthesized = p.examples[1].clone();
        synthesized.args[0].before.kind = SpecKind::Bool(false);
        refuse(1, &synthesized);
        refuse(2, &p.examples[2]);
        refuse(4, &p.examples[4]);
    }

    #[test]
    fn by_value_nested_absence_moves_to_the_callee_but_a_nested_owner_is_refused() {
        let p = fixture();
        let reports = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut Vec::new())
            .unwrap();
        let mut suite = p.clone();
        let build = |suite: &mut Program, index: usize| {
            let report = &reports.examples[index];
            assert!(report.passed(), "{report:?}");
            observed_example_harness(
                suite,
                &p.examples[index],
                &report.inputs,
                report.run.as_ref(),
            )
        };
        assert_eq!(build(&mut suite, 6).unwrap_err(), REFUSE);
        assert_eq!(suite, p);
        let (case, refs) = build(&mut suite, 5).unwrap();
        assert!(refs.is_empty());
        let run = execute(&mut suite, case);
        assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(run.output, b"\n#makoto-observations result=4");
    }

    #[test]
    fn invalid_tag_cannot_match_the_last_fieldless_variant() {
        let p = fixture();
        let reports = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut Vec::new())
            .unwrap();
        let report = &reports.examples[7];
        assert!(report.passed(), "{report:?}");
        let mut suite = p.clone();
        let (mut case, _) = observed_example_harness(
            &mut suite,
            &p.examples[7],
            &report.inputs,
            report.run.as_ref(),
        )
        .unwrap();
        let valid = execute(&mut suite.clone(), case.clone());
        assert_eq!(valid.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(valid.output, b"\n#makoto-observations result=v1");

        // Simulate the backend reading tag 2 from a two-variant enum.
        let tag = case
            .body
            .iter_mut()
            .flatten()
            .find_map(|s| match &mut s.kind {
                StmtKind::Let {
                    rv: rv @ Rvalue::Tag(_),
                    ..
                } => Some(rv),
                _ => None,
            })
            .unwrap();
        *tag = Rvalue::Use(b::cint(2, IntTy::U32));
        let invalid = execute(&mut suite, case);
        assert!(matches!(invalid.outcome, Outcome::Fault(f) if f.class.name() == "unreachable"));
        assert_eq!(invalid.output, b"\n#makoto-observations result=");
    }

    #[test]
    fn shared_mutex_output_uses_native_shape_and_releases_the_extra_reference() {
        let p = fixture();
        let reports = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut Vec::new())
            .unwrap();
        for (index, want) in [(9, "Some({7,Some(<mutex>)})"),
                              (10, "Some({7,Some(<mutex>)})"), (11, "None")] {
            let ex = &p.examples[index];
            let report = &reports.examples[index];
            assert!(report.passed(), "{report:?}");
            let mut suite = p.clone();
            let (case, refs) = observed_example_harness(
                &mut suite, ex, &report.inputs, report.run.as_ref(),
            ).unwrap();
            assert!(refs.is_empty());
            let run = execute(&mut suite, case);
            assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
            assert!(run.conformance.is_empty());
            assert_eq!(run.output, format!("\n#makoto-observations result={want}").as_bytes());
        }
        // A different execution must not inherit the expected tag or fields.
        let report = &reports.examples[11];
        let mut suite = p.clone();
        let (case, _) = observed_example_harness(
            &mut suite, &p.examples[11], &[SpecValue::Bool(true)], report.run.as_ref(),
        ).unwrap();
        let run = execute(&mut suite, case);
        assert_eq!(run.output, b"\n#makoto-observations result=Some({7,Some(<mutex>)})");
        let Outcome::Returned(ref value) = reports.examples[9].run.as_ref().unwrap().outcome else {
            panic!("missing value");
        };
        assert!(plain(&p, value, false));
        assert!(!plain(&p, value, true));
    }

    #[test]
    fn live_shared_is_refused_and_unexpected_shared_is_marked() {
        let p = fixture();
        let interp = Interpreter::new(&p).unwrap();
        let reports = interp.run_examples(&mut Vec::new()).unwrap();
        let ex = &p.examples[8];
        let absent = &reports.examples[8];
        assert!(absent.passed(), "{absent:?}");
        let live = interp
            .run_function(ex.callee, &[Value::Bool(true)], &[], &mut Vec::new())
            .unwrap();
        assert!(
            matches!(&live.outcome, Outcome::Returned(Value::Option(Some(x)))
            if matches!(x.as_ref(), Value::Shared(_)))
        );
        assert!(check_observations(&p, ex, &live).is_err());
        let mut suite = p.clone();
        let (case, _) = observed_example_harness(
            &mut suite,
            ex,
            &[SpecValue::Bool(true)],
            absent.run.as_ref(),
        )
        .unwrap();
        let run = execute(&mut suite, case);
        assert_eq!(run.outcome, Outcome::Returned(Value::Unit));
        assert_eq!(
            run.output,
            b"\n#makoto-observations result=Some(<unexpected-shared>)"
        );
    }

    #[test]
    fn unexpected_native_owner_cannot_agree_with_an_absent_result() {
        let mut p = fixture();
        let reports = Interpreter::new(&p)
            .unwrap()
            .run_examples(&mut Vec::new())
            .unwrap();
        let ex = p.examples[3].clone();
        let absent = &reports.examples[3];
        assert_eq!(
            absent.run.as_ref().unwrap().outcome,
            Outcome::Returned(Value::Option(None))
        );
        let (case, _) =
            observed_example_harness(&mut p, &ex, &[SpecValue::Bool(true)], absent.run.as_ref())
                .unwrap();
        let run = execute(&mut p, case);
        assert!(matches!(run.outcome, Outcome::Fault(f) if f.class.name() == "unreachable"));
        assert_eq!(
            run.output,
            b"\n#makoto-observations result=Some(<unexpected-linear>)"
        );
    }
}
