// Exercise the original Rust Source::term against actual Core and Ukehi Term.
use makoto_base::Span;
use makoto_core::*;
use makoto_validate::build::*;
use std::collections::BTreeMap;
use ukehi::term::{Bv,Term};

fn node(k: SpecKind) -> Spec { Spec::new(k,Ty::MathInt,Span::DUMMY) }
fn binder(id:u32)->Binder {
    Binder{id:BoundId(id),name:format!("x{id}"),ty:Ty::MathInt,range:None}
}
fn call(id:u32)->Spec { node(SpecKind::Call(SpecFnId(id),vec![s_int(0)])) }

fn names(t:&Term, acc:&mut Vec<(String,String)>) {
    match t {
        Term::App(h,args) => {
            for a in args {names(a,acc);}
            if let Term::SpecFn{module,name}=&**h {
                acc.push((module.clone(),name.clone()));
            } else {names(h,acc);}
        }
        Term::Not(a)|Term::Neg(a)=>names(a,acc),
        Term::Let(_,_,a,b)|Term::Infix(_,a,b)=>{names(a,acc);names(b,acc);}
        Term::Ite(c,a,b)=>{names(c,acc);names(a,acc);names(b,acc);}
        Term::Var(_)|Term::False|Term::True|Term::Int(_)|Term::Const(_)=>{}
        _=>panic!("unexpected source projection: {t:?}")
    }
}

pub fn agrees()->bool {
    let mut pb=ProgramBuilder::new("countdown");
    for i in 0..3 {
        let mut f=SpecFnBuilder::new(["first","second","third"][i],"same",Ty::MathInt);
        f.param("n",Ty::MathInt);
        pb.add_spec_fn(f.finish(None,s_int(0)));
    }
    let p=pb.finish();
    let param=Bv::new("n");
    let run=|s:&Spec| {
        let mut walker=source::Source{program:&p,params:BTreeMap::from([(LocalId(0),param.clone())]),
            bound:BTreeMap::new(),budget:Budget{left:32_768}};
        let result=walker.term(s,0);
        assert!(result.is_err() || walker.bound.is_empty());
        result
    };
    let a=Box::new(call(0)); let b=Box::new(call(1)); let c=Box::new(call(2));
    let mut cases:Vec<(Spec,Vec<usize>)>=vec![];
    use SpecKind as K;
    for k in [K::SelfValue,K::Result,K::Unit,K::Bool(false),K::Bool(true),K::Int("0".into()),
        K::Int("999999999999999999999999999999999999999999999".into()),K::IntMin(IntTy::I8),
        K::IntMax(IntTy::U64),K::SeqEmpty,K::None,K::Variant(TypeId(0),0,vec![]),K::Local(LocalId(0))] {
        cases.push((node(k),vec![]));
    }
    for k in [K::Old(a.clone()),K::Lift(a.clone()),K::Coerce(a.clone()),K::View(a.clone()),
        K::Not(a.clone()),K::Neg(a.clone()),K::Field(a.clone(),0),K::SeqLen(a.clone()),
        K::Some(a.clone()),K::Repeat(a.clone(),2)] {cases.push((node(k),vec![0]));}
    for op in [SpecBinOp::Add,SpecBinOp::Sub,SpecBinOp::Mul,SpecBinOp::Div,SpecBinOp::Mod,SpecBinOp::Eq,
        SpecBinOp::Ne,SpecBinOp::Lt,SpecBinOp::Le,SpecBinOp::Gt,SpecBinOp::Ge,SpecBinOp::And,SpecBinOp::Or,
        SpecBinOp::Implies,SpecBinOp::Iff] {cases.push((node(K::Binary(op,a.clone(),b.clone())),vec![0,1]));}
    for k in [K::SeqIndex(a.clone(),b.clone()),K::SeqPush(a.clone(),b.clone()),K::SeqConcat(a.clone(),b.clone())] {
        cases.push((node(k),vec![0,1]));
    }
    for k in [K::SeqSubrange(a.clone(),b.clone(),c.clone()),K::SeqUpdate(a.clone(),b.clone(),c.clone()),
        K::If(a.clone(),b.clone(),c.clone()),K::Struct(TypeId(0),vec![call(0),call(1),call(2)]),
        K::SeqLit(vec![call(0),call(1),call(2)]),K::Array(vec![call(0),call(1),call(2)]),
        K::Machine(MachineOp::BitNot,IntTy::U8,vec![call(0),call(1),call(2)]),
        K::BigBits(MachineOp::BitXor,vec![call(0),call(1),call(2)]),
        K::Call(SpecFnId(2),vec![call(0),call(1)])] {cases.push((node(k),vec![0,1,2]));}
    let mut scoped=binder(8);
    scoped.range=Some(Box::new((call(0),call(1))));
    let second=binder(9);
    for k in [K::Forall(vec![scoped.clone(),second.clone()],c.clone()),
              K::Exists(vec![scoped.clone(),second.clone()],c.clone())] {cases.push((node(k),vec![0,1,2]));}
    cases.push((node(K::Let(binder(3),a.clone(),b.clone())),vec![0,1]));
    for (spec,want) in cases {
        let Ok(t)=run(&spec) else {return false;};
        let mut got=vec![];names(&t,&mut got);
        let expected=want.into_iter().map(|id| (p.spec_fns[id].name.module.clone(),"same".to_string()));
        if !got.into_iter().eq(expected) {return false;}
    }
    let bound=|id| node(K::Bound(BoundId(id)));
    let let_term=node(K::Let(binder(1),Box::new(s_local(LocalId(0),Ty::MathInt)),Box::new(bound(1))));
    let Ok(Term::Let(bv,_,rhs,body))=run(&let_term) else {return false;};
    if *rhs!=param.var() || *body!=bv.var() {return false;}
    let mut later=binder(2);
    later.range=Some(Box::new((bound(1),bound(1))));
    let q=node(K::Forall(vec![binder(1),later],Box::new(bound(2))));
    let Ok(Term::App(_,obs))=run(&q) else {return false;};
    if !matches!(obs.as_slice(),[Term::Var(x),Term::Var(y),Term::Var(z)] if x==y && x!=z) {return false;}
    // Observe every collection constructor, including its head. Cardinality
    // must never become an arithmetic sequence length or an admitted guard.
    let insert=K::MapInsert(a.clone(),b.clone(),c.clone());
    let dom=K::MapDom(Box::new(node(insert.clone())));
    let nested=K::SetContains(Box::new(node(dom)),a.clone());
    for (k,arity,ids) in [
        (K::MapEmpty,0,vec![]), (K::SetEmpty,0,vec![]),
        (K::MapDom(a.clone()),1,vec![0]), (K::SetLen(a.clone()),1,vec![0]),
        (K::MapRemove(a.clone(),b.clone()),2,vec![0,1]),
        (K::MapGet(a.clone(),b.clone()),2,vec![0,1]),
        (K::SetInsert(a.clone(),b.clone()),2,vec![0,1]),
        (K::SetRemove(a.clone(),b.clone()),2,vec![0,1]),
        (K::SetContains(a.clone(),b.clone()),2,vec![0,1]),
        (insert,3,vec![0,1,2]), (nested,2,vec![0,1,2,0]),
    ] {
        let Ok(t)=run(&node(k)) else {return false;};
        if !matches!(&t,Term::App(h,args) if **h==Term::Const("core-opaque") && args.len()==arity) {
            return false;
        }
        let mut got=vec![];
        names(&t,&mut got);
        let want=ids.into_iter().map(|i:usize| (p.spec_fns[i].name.module.clone(),"same".to_owned()));
        if !got.into_iter().eq(want) {return false;}
    }
    // Payloads, tags, capacity and matches remain unsupported, even if
    // an outer collection operation has no arithmetic interpretation.
    for k in [K::Variant(TypeId(0),0,vec![call(0)]), K::Tag(a.clone()),K::Capacity(a.clone()),
        K::MapDom(Box::new(node(K::Match(a.clone(),vec![])))),
        K::SetLen(Box::new(node(K::Capacity(a.clone())))),
        K::MapInsert(a.clone(),b.clone(),Box::new(node(K::Tag(c.clone())))),
        K::SetRemove(a.clone(),Box::new(node(K::Variant(TypeId(0),0,vec![call(0)]))))] {
        if run(&node(k)).is_ok(){return false;}
    }
    for bad in [node(K::Match(a.clone(),vec![])),node(K::Bound(BoundId(11))),node(K::Local(LocalId(5))),
        node(K::Call(SpecFnId(99),vec![])),node(K::Let(scoped,a.clone(),a.clone())),
        node(K::Forall(vec![binder(8),binder(8)],c)),
        node(K::Let(binder(8),Box::new(bound(8)),a))] {
        if run(&bad).is_ok(){return false;}
    }
    true
}
