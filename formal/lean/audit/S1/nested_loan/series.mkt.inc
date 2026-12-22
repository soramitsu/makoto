fn relay(p: &mut Pair, other: &Pair) {
    fan(&mut p);
    p.left.flag = p.right.flag;
    p.right.bytes[0] = other.right.flag;
    fan(&mut p);
    p.right.bytes[1] = p.left.bytes[2];
}
