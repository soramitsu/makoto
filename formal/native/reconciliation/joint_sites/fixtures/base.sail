d(PSTATE.EL) then {
        tag = allocation_tag
    } else {
        tag = 0b0000
    };
    result[59 .. 56] = tag;
    return(result)
}

val AArch64_AllocationTagFromAddress : bits(64) -> bits(4)

function AArch64_AllocationTagFromAddress tagged_address = {
    return(tagged_address[59 .. 56])
}

val AArch64_MemTag_read : (bits(64), AccessDescriptor) -> bits(4)

function AArch64_MemTag_read (address, accdesc_in) = {
    memstatus : PhysMemRetStatus = undefined;
    tag : bits(4) = undefined;
    assert(accdesc_in.tagaccess & not_bool(accdesc_in.tagchecked));
    accdesc : AccessDescriptor =