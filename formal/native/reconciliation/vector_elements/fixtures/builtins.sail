function Elem_read (vector_name, e, size) = {
    assert(e >= 0 & (e + 1) * size <= 'N);
    return(vector_name[e * size + size - 1 .. e * size])
}

function Elem_set (vector_name__arg, e, size, value_name) = {
    vector_name : bits('N) = vector_name__arg;
    assert(e >= 0 & (e + 1) * size <= 'N);
    vector_name[(e + 1) * size - 1 .. e * size] = value_name;
    return(vector_name)
}
