"""Compare the qualified Norito dylib to its loadable Mach-O at the original addresses."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import uuid

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from macho import Image, require, span, unpack
from norito import sha, write_json


def commands(image):
    raw = image.data
    magic, cpu, subtype, kind, count, size, flags, reserved = unpack('8I', raw)
    require(kind == 6 and flags & 0x80 and reserved == 0, 'expected a two-level Darwin dylib')
    pos, table = 32, []
    for _ in range(count):
        code, length = unpack('II', raw, pos)
        table.append((code, bytes(span(raw, pos, length))))
        pos += length
    require(pos == 32+size, 'invalid command extent')
    return (magic,cpu,subtype,kind,flags,reserved), pos, table


def signature_blob(image, table):
    sig, = [cmd for code, cmd in table if code == 0x1d]
    require(len(sig) == 16, 'invalid signature command')
    offset, size = unpack('II', sig, 8)
    _, _, _, fileoff, filesize, _, _ = image._segment_named('__LINKEDIT')
    require(fileoff <= offset < offset+size == fileoff+filesize == len(image.data), 'invalid signature extent')
    return offset, image.data[offset:]


def signature_profile(image, table):
    """Check all CodeDirectory slots. Recognize only the two ad-hoc forms produced by this pipeline."""
    offset, sig = signature_blob(image, table)
    magic, length, count = struct.unpack_from('>III', sig)
    require(magic == 0xfade0cc0 and count in (1,3) and length <= len(sig)
            and not any(sig[length:]), 'unexpected embedded signature')
    slots, extents = {}, []
    for i in range(count):
        slot, start = struct.unpack_from('>II', sig, 12+8*i)
        require(12+8*count <= start <= length-8, 'invalid signature blob offset')
        _, n = struct.unpack_from('>II', sig, start)
        require(slot not in slots and 8 <= n <= length-start, 'invalid nested signature blob')
        slots[slot] = sig[start:start+n]
        extents.append((start,start+n))
    cursor = 12+8*count
    for lo, hi in sorted(extents):
        require(cursor <= lo and not any(sig[cursor:lo]), 'overlapping or unexplained signature data')
        cursor = hi
    require(cursor == length and 0 in slots, 'incomplete signature data')
    cd = slots[0]
    (magic,n,version,flags,hash_off,ident_off,special,code_slots,limit,hash_size,kind,platform,page) = struct.unpack_from('>9I4B',cd)
    require((magic,n,version,limit,hash_size,kind,platform,ident_off) ==
            (0xfade0c02,len(cd),0x20400,offset,32,2,0,88), 'unsupported CodeDirectory')
    spare,scatter,team,pad,limit64,exec_base,exec_limit,exec_flags = struct.unpack_from('>4I4Q',cd,40)
    require(not any((spare,scatter,team,pad,limit64,exec_base,exec_flags)), 'different code signing restrictions')
    ident = cd[ident_off:hash_off-32*special]
    require(ident == b'library.dylib\0', 'different signing identity')
    if set(slots) == {0}:
        require((flags,special,page,exec_limit) == (0x20002,0,12,image.text.size),
                'unexpected linker ad-hoc signature profile')
        profile = 'ld ad-hoc'
    else:
        require(set(slots) == {0,2,65536} and slots[2] == bytes.fromhex('fade0c010000000c00000000')
                and slots[65536] == bytes.fromhex('fade0b0100000008'), 'unexpected requirement, entitlement or CMS content')
        require((flags,special,page,exec_limit) == (2,2,14,image._segment_named('__TEXT')[4]),
                'unexpected codesign ad-hoc signature profile')
        require(cd[hash_off-64:hash_off] == hashlib.sha256(slots[2]).digest()+bytes(32),
                'invalid requirements slot')
        profile = 'codesign ad-hoc'
    stride = 1 << page
    require(code_slots == (limit+stride-1)//stride and hash_off+32*code_slots == len(cd),
            'incomplete code signature coverage')
    for i in range(code_slots):
        require(hashlib.sha256(image.data[i*stride:min((i+1)*stride,limit)]).digest()
                == cd[hash_off+32*i:hash_off+32*(i+1)], 'invalid signed page')
    return dict(profile=profile, identity='library.dylib', team=None, cd_sha256=sha(cd),
                bytes=len(sig), code_limit=limit, flags=flags, page_size=stride,
                code_slots=code_slots, special_slots=special, exec_segment_limit=exec_limit,
                exec_segment_flags=exec_flags, requirements_count=0, entitlements=False)


def compared_commands(image, table, expect_uuid):
    identity, rows = [], []
    for code, cmd in table:
        if code == 0x1b:
            require(len(cmd) == 24, 'invalid UUID command')
            u = uuid.UUID(bytes=cmd[8:24])
            require(u.variant == uuid.RFC_4122 and u.version in (3,4,5), 'unsupported Mach-O UUID')
            identity.append(str(u))
        elif code == 0x1d:
            # The previous validation binds this length to the exact signature at EOF.
            rows.append((code,cmd[:12]))
        elif code == 0x19 and cmd[8:24].rstrip(b'\0') == b'__LINKEDIT':
            # Only the file length of __LINKEDIT can change with the size of its final signature.
            require(len(cmd) == 72 and cmd[64:68] == bytes(4), 'unexpected __LINKEDIT sections')
            rows.append((code,cmd[:48]+bytes(8)+cmd[56:]))
        else:
            rows.append((code,cmd))
    require(len(identity) == int(expect_uuid), 'wrong number of Mach-O UUID commands')
    return rows, next(iter(identity),None)


def compare(reference, candidate):
    """Compare code, data, addresses, boundaries, loader contracts and all bytes outside the allowed metadata."""
    a, b = reference, candidate
    hdr_a, end_a, ca = commands(a)
    hdr_b, end_b, cb = commands(b)
    require(hdr_a == hdr_b and end_b == end_a+24, 'changed Mach-O ABI or header shape')
    off_a, _ = signature_blob(a,ca)
    off_b, _ = signature_blob(b,cb)
    require(off_a == off_b, 'changed signature offset')
    rows_a, _ = compared_commands(a,ca,False)
    rows_b, identity = compared_commands(b,cb,True)
    require(rows_a == rows_b, 'changed ordered Mach-O loader commands or mappings')
    require(a.sections == b.sections and a.starts == b.starts and a._symbols == b._symbols,
            'changed section addresses, function boundaries or symbols')
    require(a.dylibs == b.dylibs and a.bind_names == b.bind_names and a.rebases == b.rebases
            and a.patches == b.patches and a.exports == b.exports and a.data_in_code == b.data_in_code,
            'changed dynamic bindings, fixups, exports or instruction ranges')
    require(end_b <= min(sec.offset for sec in a.sections if sec.backed and sec.size)
            and not any(a.data[end_a:end_b]), 'UUID occupies live data')
    evidence = []
    for sec in a.sections:
        item = dict(segment=sec.segment,name=sec.name,address=sec.addr,size=sec.size,offset=sec.offset,
                    file_backed=sec.backed)
        if sec.backed:
            aa, bb = a.data[sec.offset:sec.offset+sec.size], b.data[sec.offset:sec.offset+sec.size]
            require(aa == bb, 'changed section bytes in '+sec.segment+','+sec.name)
            item['sha256'] = sha(aa)
        evidence.append(item)
    require(a.data[end_b:off_a] == b.data[end_b:off_b], 'changed bytes between load commands and signature')
    profiles = [signature_profile(image, cmds) for image, cmds in ((a, ca), (b, cb))]
    build, = [cmd for code, cmd in cb if code == 0x32]
    platform, deployment_target, sdk = unpack('3I', build, 8)
    code_sections = [sec for sec in b.sections if sec.segment == '__TEXT' and sec.name in
                     ('__text', '__stubs', '__stub_helper')]
    initializers = [sec.name for sec in b.sections if sec.name in
                    ('__mod_init_func', '__mod_term_func', '__init_offsets')]
    ordered_commands = b''.join(row for _, row in rows_b)
    return dict(reference_image_sha256=sha(a.data), image_sha256=sha(b.data), uuid=identity,
                code_signatures=profiles, sections=evidence, function_starts=len(a.starts),
                cpu_type=hdr_b[1], cpu_subtype=hdr_b[2], mach_header_flags=hdr_b[4],
                platform=platform, minimum_os_packed=deployment_target, sdk_packed=sdk,
                entry_load_commands=[hex(code) for code, _ in cb if code in (4, 5, 0x11, 0x1a, 0x80000028)],
                initializer_sections=initializers, loader_commands_sha256=sha(ordered_commands),
                identical_instruction_and_stub_bytes=sum(sec.size for sec in code_sections),
                symbols=sum(map(len,a._symbols.values())), fixups=len(a.patches), rebases=len(a.rebases),
                bindings=[dict(address=p,symbol=x[0],library_ordinal=x[1],addend=x[2]) for p,x in sorted(a.bind_names.items())],
                shared_libraries=a.dylibs, identical_file_interval=[end_b,off_a],
                identical_file_interval_sha256=sha(a.data[end_b:off_a]),
                metadata='LC_UUID and its header counters, __LINKEDIT file length, LC_CODE_SIGNATURE length, '
                         'and the independently verified ad-hoc signature. All segment virtual addresses, '
                         'page protections and platform commands agree. Each image has its own SHA-256 and CodeDirectory.')


def mutations(reference, candidate, folder):
    sec = {(x.segment,x.name):x for x in candidate.sections}
    mutations = []
    for label,key in [('instruction',('__TEXT','__text')),('constant',('__TEXT','__const')),
                      ('relocated_data',('__DATA_CONST','__const'))]:
        pos=sec[key].offset
        mutations.append((label,pos,bytes([candidate.data[pos]^1]),'changed section bytes'))
    _,_,cmds=commands(candidate)
    dyld, = [cmd for code,cmd in cmds if code == 0x80000022]
    start,size=unpack('II',dyld,32)
    token=b'_memcpy\0'
    pos=candidate.data.find(token,start,start+size)
    require(pos >= start and len(token) == len(b'_memset\0'), 'missing lazy binding mutation site')
    mutations.append(('call_binding', pos, b'_memset\0', 'changed dynamic bindings'))
    # Control cases for loader policy and the CodeDirectory independent of executable bytes.
    header_flags, = unpack('I', candidate.data, 24)
    mutations.append(('header_flags', 24, struct.pack('<I', header_flags ^ 0x01000000), 'changed Mach-O ABI'))
    sig_offset, signature = signature_blob(candidate, cmds)
    first_cd = next(struct.unpack_from('>I', signature, 16 + 8*i)[0]
                    for i in range(struct.unpack_from('>I', signature, 8)[0])
                    if struct.unpack_from('>I', signature, 12 + 8*i)[0] == 0)
    first_hash = sig_offset + first_cd + struct.unpack_from('>I', signature, first_cd + 16)[0]
    mutations.append(('codesign_page_hash', first_hash, bytes([candidate.data[first_hash] ^ 1]), 'invalid signed page'))
    rows={}
    for label,pos,replacement,expected in mutations:
        altered=bytearray(candidate.data)
        altered[pos:pos+len(replacement)]=replacement
        path=folder/(label+'.dylib')
        path.write_bytes(altered)
        try:
            compare(reference,Image(path))
        except ValueError as exc:
            require(str(exc).startswith(expected), 'wrong mutation rejection: '+str(exc))
            rows[label]=str(exc)
        else:
            raise ValueError('accepted mutation '+label)
    return rows


def run(reference_file, candidate_file, reference_receipt, expected_receipt_sha256, out):
    receipt=Path(reference_receipt).read_bytes()
    require(sha(receipt) == expected_receipt_sha256, 'different qualified reference receipt')
    r=json.loads(receipt)
    baseline=r.get('image_sha256',r.get('build',{}).get('image_sha256'))
    with tempfile.TemporaryDirectory(prefix='norito-load-identity-') as temp:
        root=Path(temp)
        originals=[]
        for tag,path in [('reference',reference_file),('candidate',candidate_file)]:
            folder=root/tag
            folder.mkdir()
            target=folder/'library.dylib'
            target.write_bytes(Path(path).read_bytes())
            originals.append(target)
        a,b=map(Image,originals)
        require(baseline == sha(a.data), 'reference receipt does not identify original image')
        result=compare(a,b)
        for path in originals:
            subprocess.run(['/usr/bin/codesign','--verify','--strict',str(path)],check=True)
        # Only the fully checked candidate is loaded. Child process isolates the loader state.
        subprocess.run([sys.executable,'-I','-c','import ctypes,sys; ctypes.CDLL(sys.argv[1])',str(originals[1])],check=True)
        result.update(reference_receipt_sha256=expected_receipt_sha256,check_source_sha256=sha(Path(__file__).read_bytes()),
                      mutation_controls=mutations(a,b,root),darwin_load='dlopen passed',
                      signature_check='codesign --verify --strict passed for both images')
    out=Path(out)
    out.parent.mkdir(parents=True,exist_ok=True)
    write_json(out,result)
    return result


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('reference','candidate','reference-receipt','reference-receipt-sha256','out'):
        parser.add_argument('--'+key,required=True)
    args=parser.parse_args()
    print(run(args.reference,args.candidate,args.reference_receipt,args.reference_receipt_sha256,args.out)['image_sha256'])
