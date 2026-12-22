// Included by a test-only sibling of the unmodified Sched impl.
use super::*;
use crate::builtins::Outcome;
use makoto_core::{HostOp, SyncOp::*};
use std::io::Write;

fn raw(n: u64) -> Value { Value::Int(n.into(),IntTy::U64) }
fn byte(n: u8) -> Value { Value::Int(n.into(),IntTy::U8) }
fn value(v: &Value) -> i128 {
    match v {
        Value::Int(x, _) if *x == -(errno::ECANCELED as i128) => -3,
        Value::Int(x, _) if *x == -(errno::ETIMEDOUT as i128) => -2,
        Value::Int(x, _) => *x,
        Value::Unit => -4,
        _ => panic!("unexpected scalar"),
    }
}
fn outcome(out: Outcome) -> i128 {
    match out {
        Outcome::Blocked => -1,
        Outcome::Done(v) | Outcome::Switch(v) => value(&v),
    }
}
fn status(m: &TaskMeta, answer: i128) -> String {
    let (tag, d) = match m.wait {
        Wait::Ready => (0,0),
        Wait::Park(d) => (1,d.unwrap_or(u64::MAX)),
        Wait::Sleep(d) => (2,d),
        Wait::Join(i) => (3,i),
    };
    format!("{tag} {d} {} {} {answer}",m.permit as u8,m.cancelled as u8)
}
fn entry(i: u64, mode: u64) -> TaskMeta {
    let mut m = TaskMeta::new(i);
    match mode {
        0 => (),
        1 => m.wake(raw(71)),
        2 => m.wait = Wait::Park(None),
        3 => m.wait = Wait::Park(Some(5)),
        4 => m.wait = Wait::Sleep(5),
        5 => m.wait = Wait::Sleep(1),
        6 => m.wait = Wait::Join(7),
        7 => { m.done = true; m.result = Some(raw(73)); },
        8 => m.wait = Wait::Sleep(u64::MAX),
        9 => m.wait = Wait::Park(Some(0)),
        _ => unreachable!(),
    }
    m
}
fn done(out: Outcome) -> Value {
    let Outcome::Done(v) = out else { panic!("expected nonswitching operation") };
    v
}
#[test]
fn cooperative_observations() {
    let mut out = std::io::BufWriter::new(std::fs::File::create(
        std::env::var_os("MAKOTO_TASK_TRANSCRIPT").unwrap()).unwrap());
    let p = crate::tests_02::cooperative_program();
    std::fs::write(std::env::var_os("MAKOTO_TASK_PROGRAM").unwrap(),p.to_canonical_json().unwrap()).unwrap();
    let mut m = Machine::new(&p,crate::Limits::default(),false,None);
    for seed in [0,1,462,1u64<<63,u64::MAX] {
        for code in 0..1000u64 {
            m.sched = Sched::new(seed);
            m.sched.now = seed % 9;
            m.cur = TaskMeta::new(0);
            for (id,k) in [(3,code/100),(2,(code/10)%10),(1,code%10)] {
                let mut meta = entry(id,k);
                meta.wake_dst = Some(LocalId(0));
                let mut frame = m.enter(p.entry.unwrap(),vec![],None).ok().unwrap();
                frame.slots[0] = Slot::Val(raw(93));
                m.sched.tasks.insert(id,Parked{meta,frames:vec![frame]});
            }
            let (who,v) = match m.reschedule(None) {
                Ok(stack) => {
                    assert!(m.cur.wake_dst.is_none() && m.cur.wake_value.is_none());
                    assert_eq!(m.cur.wait,Wait::Ready);
                    assert!(!m.cur.done && !m.sched.tasks.contains_key(&m.cur.id));
                    assert_eq!(m.sched.tasks.len(),2);
                    (m.cur.id,value(stack.last().unwrap().slots[0].value().unwrap()))
                },
                Err(Abort::Inconclusive(s)) if s.starts_with("deadlock:") => (0,-1),
                _ => panic!("unexpected dispatch"),
            };
            writeln!(out,"s {seed} {code} {who} {v} {} {}",m.sched.now,m.sched.rng.0).unwrap();
        }
    }
    for kind in 0..3 {
        for now in [0,1,5,u64::MAX-1,u64::MAX] {
            for d in [0,1,4,5,6,u64::MAX-1,u64::MAX] {
                for flags in 0..4 {
                    m.cur=TaskMeta::main();
                    m.sched.now=now;
                    m.cur.permit=flags&1!=0;
                    m.cur.cancelled=flags&2!=0;
                    let mut args=[Slot::Val(raw(d))];
                    let r=match kind {
                        0 => m.cooperative_sync(TaskPark,&mut args),
                        1 => m.cooperative_sleep(HostOp::SleepUntil,&mut args),
                        _ => m.cooperative_sleep(HostOp::Sleep,&mut args),
                    }.ok().unwrap();
                    assert!(!matches!(r,Outcome::Done(_)));
                    writeln!(out,"p {kind} {now} {d} {flags} {}",status(&m.cur,outcome(r))).unwrap();
                }
            }
        }
    }
    for mode in 0..10u64 {
        for pattern in 1..256u64 {
            m.sched=Sched::new(0);
            m.cur=TaskMeta::main();
            m.sched.tasks.insert(2,Parked{meta:entry(2,mode),frames:vec![]});
            let mut digits=pattern;
            while digits>1 {
                let (op,x)=if digits&1==0 {(TaskCancel,Value::Task(2))} else {(TaskUnpark,raw(2))};
                assert!(matches!(m.cooperative_sync(op,&mut[Slot::Val(x)]),Ok(Outcome::Done(Value::Unit))));
                digits/=2;
            }
            let t=m.sched.meta_mut(2).unwrap();
            writeln!(out,"h {mode} {pattern} {}",status(t,t.wake_value.as_ref().map_or(-1,value))).unwrap();
        }
    }
    for k in 0..5 {
        for &a in &[0u8,1,127,128,255] {
            for &b in &[0u8,1,127,128,255] {
                for &u in &[0u8,1,127,128,255] {
                    m.sched=Sched::new(700);
                    let cell=done(m.cooperative_sync(AtomicNew,&mut[Slot::Val(byte(a))]).ok().unwrap());
                    let Value::Atomic(id)=cell else { panic!() };
                    let op=[AtomicLoad,AtomicStore,AtomicSwap,AtomicCompareExchange,AtomicFetchAddWrap][k];
                    let mut args=[Slot::Val(cell.clone()),Slot::Val(byte(b)),Slot::Val(byte(u))];
                    let n=[1,2,2,3,2][k];
                    let answer=done(m.cooperative_sync(op,&mut args[..n]).ok().unwrap());
                    let state=done(m.cooperative_sync(AtomicIntoInner,&mut[Slot::Val(cell)]).ok().unwrap());
                    assert!(m.sched.cell(id).is_err());
                    writeln!(out,"a {k} {a} {b} {u} {} {}",value(&state),value(&answer)).unwrap();
                }
            }
        }
    }
    for x in 0..256u64 {
        m.sched=Sched::new(0);
        let cell=done(m.cooperative_sync(MutexNew,&mut[Slot::Val(raw(x))]).ok().unwrap());
        let Value::Mutex(id)=cell else {panic!()};
        let before=m.sched.lock(id).ok().unwrap().unwrap();
        assert!(matches!(m.sched.lock(id),Ok(None)));
        m.sched.unlock(id,raw(255-x)).ok().unwrap();
        assert!(m.sched.unlock(id,raw(0)).is_err());
        let after=done(m.cooperative_sync(MutexIntoInner,&mut[Slot::Val(cell)]).ok().unwrap());
        assert!(m.sched.cell(id).is_err());
        writeln!(out,"k {x} {} {}",value(&before),value(&after)).unwrap();
    }
    for seq in 0..4 {
        for ret in 0..64 {
            m.sched=Sched::new(0);
            m.cur=TaskMeta::main();
            let worker=m.enter(p.entry.unwrap(),vec![],None).ok().unwrap();
            let id=m.sched.spawn(worker);
            assert_eq!(id,2);
            assert_eq!(m.sched.live_tasks(),2);
            let join=seq<2;
            let op=if join {TaskJoin} else {TaskDetach};
            let mut answer=-1;
            if seq%2==0 {
                let r=m.cooperative_sync(op,&mut[Slot::Val(Value::Task(2))]).ok().unwrap();
                if join {assert!(matches!(r, Outcome::Blocked));}
                else {assert!(matches!(r,Outcome::Done(Value::Unit)));}
            }
            let worker=m.sched.tasks.remove(&2).unwrap();
            let parent=std::mem::replace(&mut m.cur,worker.meta);
            m.sched.tasks.insert(1,Parked{meta:parent,frames:vec![]});
            m.finish_task(raw(ret));
            m.cur=m.sched.tasks.remove(&1).unwrap().meta;
            let retained=m.sched.tasks.contains_key(&2);
            if seq%2==1 {
                let r=m.cooperative_sync(op,&mut[Slot::Val(Value::Task(2))]).ok().unwrap();
                if join {assert!(matches!(r,Outcome::Switch(_))); answer=outcome(r);}
                else {assert!(matches!(r,Outcome::Done(Value::Unit)));}
            } else if let Some(v)=&m.cur.wake_value {answer=value(v);}
            assert!(m.sched.tasks.is_empty());
            assert!(m.cooperative_sync(TaskJoin,&mut[Slot::Val(Value::Task(2))]).is_err());
            writeln!(out,"l {seq} {ret} {} {}",retained as u8,answer).unwrap();
        }
    }
    for seed in 0..256 {
        let trace=crate::tests_02::cooperative_entry(&p,seed);
        writeln!(out,"r {seed} {trace}").unwrap();
    }
    m.cur=TaskMeta::main();
    m.sched=Sched::new(0);
    assert_eq!(value(&done(m.cooperative_sync(TaskCurrent,&mut[]).ok().unwrap())),1);
    assert_eq!(value(&done(m.cooperative_sync(RuntimeWorkers,&mut[]).ok().unwrap())),1);
    assert_eq!(value(&done(m.cooperative_sync(makoto_core::SyncOp::TaskId,&mut[Slot::Val(Value::Task(2))]).ok().unwrap())),2);
    assert!(matches!(m.cooperative_sync(TaskYield,&mut[]),Ok(Outcome::Switch(Value::Unit))));
    assert!(matches!(m.cooperative_sync(TaskUnpark,&mut[Slot::Val(raw(1))]),Ok(Outcome::Done(Value::Unit))));
    assert!(m.cur.permit);
    out.flush().unwrap();
}
