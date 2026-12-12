//! The length/status returned by a lookup is a function of the two immutable
//! byte sequences alone. No equation is available for capture or for live reads.
//! Recover a forwarded lookup only from the complete checked function body.
use super::*;

pub(super) fn lookup_result(p: &Program, f: &Func, snap: &[Option<Term>]) -> Option<Term> {
    let [data, name, out] = f.params.as_slice() else { return None };
    if (data.mode, name.mode, out.mode) != (ParamMode::Ref, ParamMode::Ref, ParamMode::RefMut)
        || f.ret != Ty::Int(IntTy::I64)
    {
        return None;
    }
    let mut image = snap.get(data.local.index())?.clone()?;
    let key = snap.get(name.local.index())?.clone()?;
    let lookup = Some(Intrinsic::Heap(HeapOp::EnvLookup));
    if f.intrinsic != lookup {
        // The wrapper may only borrow one byte-vector field, forward the
        // whole name and output loans, and return the call's unmodified result.
        let [call, ret] = f.body.as_deref()? else { return None };
        let StmtKind::Call { dst: Some(dst), callee: Callee::Fn(id), args, ghost_args } = &call.kind else {
            return None;
        };
        let [Arg::Shared(bytes), Arg::Shared(n), Arg::Mut(buffer)] = args.as_slice() else { return None };
        let [Proj::Field(i)] = bytes.proj.as_slice() else { return None };
        if p.fns.get(id.index())?.intrinsic != lookup || !ghost_args.is_empty()
            || !matches!(&ret.kind, StmtKind::Return { value: Some(Operand::Copy(local)) } if local == dst)
            || bytes.local != data.local || *n != Place::local(name.local) || *buffer != Place::local(out.local)
        {
            return None;
        }
        let Ty::Struct(sid) = f.locals.get(data.local.index())?.ty else { return None };
        let (field, ty) = field_name(p, sid, *i, call.span).ok()?;
        if ty != Ty::Vec(Box::new(Ty::Int(IntTy::U8))) {
            return None;
        }
        image = elements(p, &ty, Term::Proj(Box::new(image), field));
    }
    Some(app(Term::Const("Makoto.V2.Env.lookup"), vec![image, key]))
}
