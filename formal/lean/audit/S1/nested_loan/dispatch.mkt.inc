fn relay(p: &mut Pair, other: &Pair) {
    fan(&mut p);
}

fn dispatch(p: &mut [Pair; 2]) {
    relay(&mut p[1], &p[0]);
}
