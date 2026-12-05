// Compile the unchanged Descent implementation against the real Ukehi Term.
// Good and bad own calls occupy the same slots of each expression skeleton.
use makoto_core::QName;
use ukehi::term::{app, infix, int, le, lt, nat, seq_get, seq_len, Bv, Carrier, Op, Pat, Term};
use descent::{Descent, Measure};

fn named(module: &str,name: &str) -> Term {
    Term::SpecFn { module:module.into(), name:name.into() }
}
fn templates(x:Term, n:&Bv)->Vec<Term>{
    let b=Bv::new("local");
    let bx=Box::new(x.clone());
    let atom=Box::new(int(4));
    let c=Carrier::Int;
    vec![
        Term::Not(bx.clone()),Term::Neg(bx.clone()),Term::BNot(bx.clone()),
        Term::Proj(bx.clone(),"f_left".into()),
        infix(Op::Add,x.clone(),int(0)),infix(Op::Mul,int(2),x.clone()),
        Term::Forall(b.clone(),c.clone(),bx.clone()),Term::Exists(b.clone(),c.clone(),bx.clone()),
        Term::Ite(bx.clone(),atom.clone(),atom.clone()),
        Term::Dite(b.clone(),atom.clone(),bx.clone(),atom.clone()),
        Term::CIte(c.clone(),atom.clone(),atom.clone(),bx.clone()),
        Term::CDite(c.clone(),b.clone(),bx.clone(),atom.clone(),atom.clone()),
        Term::Let(b.clone(),c.clone(),bx.clone(),atom.clone()),
        Term::Let(b.clone(),c.clone(),atom.clone(),bx.clone()),
        Term::Match(bx.clone(),vec![(Pat::Wild,int(0))]),
        Term::Match(atom.clone(),vec![(Pat::None,int(0)),(Pat::Some(Some(b.clone())),x.clone())]),
        Term::StructUpdate(bx.clone(),"f_right".into(),atom.clone()),
        Term::StructUpdate(atom.clone(),"f_right".into(),bx.clone()),
        Term::StructLit(c.clone(),vec![("f_left".into(),int(0)),("f_right".into(),x.clone())]),
        Term::ListLit(c,vec![int(0),x.clone()]),
        app(named("other","counter"),vec![x.clone()]),
        app(named("sample","unrelated"),vec![x.clone()]),
        app(x.clone(),vec![n.var()]),
        seq_len(x.clone()),seq_get(n.var(),x.clone()),
        app(Term::Const("Makoto.Seq.subrange"),vec![n.var(),int(0),x]),
    ]
}

pub fn agrees()->bool{
    let own=QName::new("sample","counter");
    let n=Bv::new("n");
    let run=|t:&Term,has_bound:bool|{
        let mut s=Descent::new(&own,Measure::Scalar(0),std::slice::from_ref(&n));
        if has_bound{s.check_requires(&[le(int(0),n.var())]).unwrap();}
        s.walk(t,0).map(|_|s.calls)
    };
    let call=|v|app(named("sample","counter"),vec![v]);
    let good=call(infix(Op::Sub,n.var(),int(1)));
    let bad=call(n.var());
    if !templates(good.clone(),&n).iter().all(|t|run(t,true)==Ok(1)) {return false;}
    if templates(bad.clone(),&n).iter().any(|t|run(t,true).is_ok()){return false;}
    let b=Bv::new("alias");
    let alias=Term::Let(b.clone(),Carrier::Int,Box::new(infix(Op::Sub,n.var(),int(1))),Box::new(call(b.var())));
    if run(&alias,true)!=Ok(1){return false;}
    let sibling=Term::ListLit(Carrier::Int,vec![alias,call(b.var())]);
    if run(&sibling,true).is_ok(){return false;}
    let guard=Box::new(le(int(0),n.var()));
    let yes=Term::Ite(guard.clone(),Box::new(good.clone()),Box::new(int(0)));
    let no=Term::Ite(guard.clone(),Box::new(int(0)),Box::new(good.clone()));
    if run(&yes,false)!=Ok(1) || run(&no,false).is_ok(){return false;}
    if run(&infix(Op::Add,yes,good.clone()),false).is_ok(){return false;}
    if run(&app(named("other","counter"),vec![]),false)!=Ok(0){return false;}
    for t in [n.var(),Term::Const("decide"),Term::Ctor{module:"sample".into(),ty:"T".into(),variant:"X".into()},
        nat(4),int(0),Term::True,Term::False,Term::BTrue,Term::BFalse,Term::Unit,Term::Type(Carrier::Int),
        Term::NoneLit(Carrier::Int),named("other","counter")] {
        if run(&t,false)!=Ok(0){return false;}
    }
    for t in [Term::Hole,named("sample","counter"),Term::Forall(n.clone(),Carrier::Int,Box::new(int(0))),
        Term::Let(n.clone(),Carrier::Int,Box::new(int(0)),Box::new(int(0)))] {
        if run(&t,false).is_ok(){return false;}
    }
    let mut recursion=Descent::new(&own,Measure::Scalar(0),std::slice::from_ref(&n));
    if recursion.check_requires(&[le(int(0),n.var()),good]).is_ok(){return false;}
    let hi=Bv::new("end");let lo=Bv::new("at");
    let mut interval=Descent::new(&own,Measure::Interval{high:0,low:1},&[hi.clone(),lo.clone()]);
    interval.check_requires(&[le(lo.var(),hi.var())]).unwrap();
    let shorter=app(named("sample","counter"),vec![hi.var(),infix(Op::Add,lo.var(),int(1))]);
    if interval.walk(&shorter,0).is_err() || interval.calls!=1{return false;}
    let mut prefix=Descent::new(&own,Measure::Length(0),std::slice::from_ref(&n));
    prefix.check_requires(&[lt(int(0),seq_len(n.var()))]).unwrap();
    let args=vec![n.var(),int(0),infix(Op::Sub,seq_len(n.var()),int(1))];
    let shorten=call(app(Term::Const("Makoto.Seq.subrange"),args));
    prefix.walk(&shorten,0).is_ok() && prefix.calls==1
}
