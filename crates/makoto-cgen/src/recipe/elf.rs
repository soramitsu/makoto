//! Loader-facing checks for the static Linux release recipes. The release verifier
//! separately reproduces the entire file and compares its digest.

pub(super) const X86_64: u16 = 62;
pub(super) const AARCH64: u16 = 183;

const ELF_HEADER: usize = 64;
const PROGRAM_HEADER: usize = 56;
const SECTION_HEADER: usize = 64;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_GNU_STACK: u32 = 0x6474e551;

// Each record is checked against its ELF64 size before its fields are read.
fn u16_at(record: &[u8], offset: usize) -> u16 {
    u16::from_le_bytes(record[offset..offset + 2].try_into().unwrap())
}

fn u32_at(record: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes(record[offset..offset + 4].try_into().unwrap())
}

fn u64_at(record: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes(record[offset..offset + 8].try_into().unwrap())
}

fn table(image: &[u8], offset: u64, count: u16, size: usize) -> Result<&[u8], &'static str> {
    let offset = usize::try_from(offset).map_err(|_| "ELF table offset exceeds host size")?;
    image
        .get(offset..)
        .and_then(|tail| tail.get(..usize::from(count) * size))
        .ok_or("ELF header table exceeds file bounds")
}

fn contents<'a>(image: &'a [u8], section: &[u8]) -> Result<&'a [u8], &'static str> {
    let start = usize::try_from(u64_at(section, 24)).map_err(|_| "invalid ELF section offset")?;
    let length = usize::try_from(u64_at(section, 32)).map_err(|_| "invalid ELF section length")?;
    image
        .get(start..)
        .and_then(|tail| tail.get(..length))
        .ok_or("ELF section exceeds file bounds")
}

// A static link resolves libc references inside the finished image. Check the
// compiler's object before linking, while those references are still visible.
pub(super) fn inspect_object(image: &[u8], machine: u16) -> Result<(), &'static str> {
    inspect_object_for(image, machine, false)
}

pub(super) fn inspect_services_object(image: &[u8], machine: u16) -> Result<(), &'static str> {
    inspect_object_for(image, machine, true)
}

// Only public declarations from the embedded ABI can extend the generated
// object's import list. Unlinked external libraries cannot satisfy these calls.
fn runtime_import(name: &[u8]) -> bool {
    let Ok(name) = std::str::from_utf8(name) else { return false };
    if !name.starts_with("mk_") { return false; }
    include_str!("../rt_abi.h").lines().any(|line| {
        let Some((decl, _)) = line.split_once('(') else { return false };
        matches!(decl.split_once(' '), Some(("void" | "uint64_t" | "int64_t" | "uint32_t", n)) if n.trim_start_matches('*') == name)
    })
}

fn inspect_object_for(image: &[u8], machine: u16, runtime: bool) -> Result<(), &'static str> {
    let header = image.get(..ELF_HEADER).ok_or("truncated ELF object")?;
    if &header[..7] != b"\x7fELF\x02\x01\x01"
        || !matches!(machine, X86_64 | AARCH64)
        || u16_at(header, 18) != machine
        || u16_at(header, 16) != 1
        || usize::from(u16_at(header, 58)) != SECTION_HEADER
    {
        return Err("expected a relocatable ELF64 object for the selected target");
    }
    let sections = table(image, u64_at(header, 40), u16_at(header, 60), SECTION_HEADER)?;
    let mut symbol_tables = sections
        .chunks_exact(SECTION_HEADER)
        .filter(|sh| u32_at(sh, 4) == 2);
    let symtab = symbol_tables.next().ok_or("missing ELF symbol table")?;
    if symbol_tables.next().is_some() || u64_at(symtab, 56) != 24 {
        return Err("unexpected ELF symbol table");
    }
    let strtab = sections
        .chunks_exact(SECTION_HEADER)
        .nth(u32_at(symtab, 40) as usize)
        .filter(|sh| u32_at(sh, 4) == 3)
        .ok_or("missing ELF symbol string table")?;
    let strings = contents(image, strtab)?;
    let symbols = contents(image, symtab)?;
    if !symbols.starts_with(&[0; 24]) || symbols.len() % 24 != 0 {
        return Err("malformed ELF symbol table");
    }
    for symbol in symbols[24..].chunks_exact(24) {
        if u16_at(symbol, 6) != 0 {
            continue;
        }
        let name = strings
            .get(u32_at(symbol, 0) as usize..)
            .ok_or("invalid ELF symbol name offset")?;
        let end = name
            .iter()
            .position(|&ch| ch == 0)
            .ok_or("unterminated ELF symbol name")?;
        let allowed = match &name[..end] {
            b"exit" | b"stdin" | b"stdout" | b"stderr" | b"memcpy" | b"memmove" | b"memset" | b"calloc"
            | b"free" | b"fwrite" | b"fflush" | b"fputs" | b"fgetc" | b"ferror" => true,
            // The portable CRC routines can dispatch to a PCLMUL implementation.
            b"__cpu_model" | b"__cpu_indicator_init" | b"__cpu_features2" => machine == X86_64,
            _ => false,
        };
        if !allowed && !(runtime && runtime_import(&name[..end])) {
            return Err("generated Linux object references an unsupported external symbol");
        }
    }
    Ok(())
}

pub(super) fn inspect(image: &[u8], machine: u16) -> Result<(), &'static str> {
    let header = image.get(..ELF_HEADER).ok_or("truncated ELF header")?;
    if &header[..7] != b"\x7fELF\x02\x01\x01"
        || !matches!(header[7], 0 | 3)
        || header[8] != 0
        || u16_at(header, 16) != 2
        || u32_at(header, 20) != 1
        || u32_at(header, 48) != 0
        || usize::from(u16_at(header, 52)) != ELF_HEADER
    {
        return Err("expected a little-endian ELF64 Linux executable");
    }
    if !matches!(machine, X86_64 | AARCH64) || u16_at(header, 18) != machine {
        return Err("ELF machine differs from the selected release target");
    }
    let count = u16_at(header, 56);
    if u64_at(header, 32) != ELF_HEADER as u64
        || usize::from(u16_at(header, 54)) != PROGRAM_HEADER
        || count == 0
        || usize::from(count) * PROGRAM_HEADER > 65536
    {
        return Err("invalid ELF program header table");
    }
    let entry = u64_at(header, 24);
    if machine == AARCH64 && entry % 4 != 0 {
        return Err("unaligned AArch64 entry point");
    }
    let programs = table(image, u64_at(header, 32), count, PROGRAM_HEADER)?;
    // Use the linker recipe's maximum load-page size. AArch64 Linux can
    // map this same image using 4 KiB, 16 KiB, or 64 KiB pages.
    let page_size = if machine == AARCH64 { 65536 } else { 4096 };
    let mut previous_load_end = 0;
    let mut found_entry = false;
    let mut found_stack = false;
    for ph in programs.chunks_exact(PROGRAM_HEADER) {
        let kind = u32_at(ph, 0);
        let flags = u32_at(ph, 4);
        let offset = u64_at(ph, 8);
        let addr = u64_at(ph, 16);
        let file_size = u64_at(ph, 32);
        let mem_size = u64_at(ph, 40);
        let align = u64_at(ph, 48);
        if offset
            .checked_add(file_size)
            .is_none_or(|end| end > image.len() as u64)
        {
            return Err("ELF segment exceeds file bounds");
        }
        match kind {
            PT_LOAD => {
                let end = addr.checked_add(mem_size).ok_or("ELF load address overflow")?;
                if file_size > mem_size
                    || !matches!(flags, 4 | 5 | 6)
                    || !align.is_power_of_two()
                    || align < page_size
                    || addr % align != offset % align
                    || (addr & !(page_size - 1)) < previous_load_end
                {
                    return Err("invalid or overlapping ELF load segment");
                }
                previous_load_end = end;
                // The entry must execute file-backed instructions, including the
                // entire first instruction word on architectures with fixed width.
                let entry_size = if machine == AARCH64 { 4 } else { 1 };
                found_entry |= flags == 5
                    && entry >= addr
                    && entry
                        .checked_add(entry_size)
                        .is_some_and(|last| last <= addr + file_size);
            }
            PT_DYNAMIC | PT_INTERP => return Err("release ELF requests dynamic linking"),
            PT_GNU_STACK => {
                if found_stack || flags != 6 || file_size != 0 {
                    return Err("invalid or executable ELF stack");
                }
                found_stack = true;
            }
            // NULL, NOTE, PHDR, TLS, GNU_EH_FRAME, GNU_RELRO and GNU_PROPERTY.
            0 | 4 | 6 | 7 | 0x6474e550 | 0x6474e552 | 0x6474e553 => {}
            _ => return Err("unsupported ELF program header"),
        }
    }
    if !found_entry || !found_stack {
        return Err("ELF needs a file-backed entry point and a non-executable stack");
    }
    let section_offset = u64_at(header, 40);
    let sections = u16_at(header, 60);
    if section_offset == 0 && sections == 0 && u16_at(header, 62) == 0 {
        return Ok(());
    }
    if section_offset < ELF_HEADER as u64
        || sections == 0
        || u16_at(header, 62) >= sections
        || usize::from(u16_at(header, 58)) != SECTION_HEADER
    {
        return Err("invalid ELF section header table");
    }
    for sh in table(image, section_offset, sections, SECTION_HEADER)?.chunks_exact(SECTION_HEADER) {
        if matches!(u32_at(sh, 4), 6 | 11) {
            return Err("release ELF contains a dynamic section or dynamic symbols");
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn image(machine: u16) -> Vec<u8> {
        let mut image = vec![0; 512];
        image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        image[16..18].copy_from_slice(&2u16.to_le_bytes());
        image[18..20].copy_from_slice(&machine.to_le_bytes());
        image[20..24].copy_from_slice(&1u32.to_le_bytes());
        image[24..32].copy_from_slice(&0x20100u64.to_le_bytes());
        image[32..40].copy_from_slice(&64u64.to_le_bytes());
        image[52..54].copy_from_slice(&64u16.to_le_bytes());
        image[54..56].copy_from_slice(&56u16.to_le_bytes());
        image[56..58].copy_from_slice(&2u16.to_le_bytes());
        let load = &mut image[64..120];
        load[..4].copy_from_slice(&PT_LOAD.to_le_bytes());
        load[4..8].copy_from_slice(&5u32.to_le_bytes());
        load[16..24].copy_from_slice(&0x20000u64.to_le_bytes());
        load[32..40].copy_from_slice(&512u64.to_le_bytes());
        load[40..48].copy_from_slice(&512u64.to_le_bytes());
        load[48..56].copy_from_slice(&65536u64.to_le_bytes());
        image[120..124].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
        image[124..128].copy_from_slice(&6u32.to_le_bytes());
        image
    }

    #[test]
    fn static_release_layout_and_machine_are_checked() {
        for machine in [AARCH64, X86_64] {
            let good = image(machine);
            inspect(&good, machine).unwrap();
            for end in 0..good.len() {
                assert!(inspect(&good[..end], machine).is_err());
            }
            for (index, byte) in [
                (5, 2),
                (16, 3),
                (32, 128),
                (54, 48),
                (57, 0xff),
                (70, 0xff),
                (68, 7),
                (96, 1),
                (105, 1),
                (112, 3),
                (124, 7),
            ] {
                let mut changed = good.clone();
                changed[index] = byte;
                assert!(inspect(&changed, machine).is_err(), "accepted change at {index}");
            }
        }
        assert!(inspect(&image(AARCH64), X86_64).is_err());
        let mut bad_entry = image(AARCH64);
        bad_entry[24] = 1;
        assert!(inspect(&bad_entry, AARCH64).is_err());
    }

    #[test]
    fn dynamic_segments_and_symbols_are_refused() {
        for kind in [PT_INTERP, PT_DYNAMIC, 0xf00d] {
            let mut changed = image(X86_64);
            changed[56..58].copy_from_slice(&3u16.to_le_bytes());
            changed[176..180].copy_from_slice(&kind.to_le_bytes());
            assert!(inspect(&changed, X86_64).is_err());
        }
        for kind in [6u32, 11] {
            let mut changed = image(AARCH64);
            changed[40..48].copy_from_slice(&384u64.to_le_bytes());
            changed[58..60].copy_from_slice(&64u16.to_le_bytes());
            changed[60..62].copy_from_slice(&2u16.to_le_bytes());
            changed[452..456].copy_from_slice(&kind.to_le_bytes());
            assert!(inspect(&changed, AARCH64).is_err());
        }
    }

    #[test]
    fn writable_load_cannot_remap_an_executable_page() {
        let mut bytes = image(AARCH64);
        bytes[56..58].copy_from_slice(&3u16.to_le_bytes());
        let data = &mut bytes[176..232];
        data[..4].copy_from_slice(&PT_LOAD.to_le_bytes());
        data[4..8].copy_from_slice(&6u32.to_le_bytes());
        data[8..16].copy_from_slice(&512u64.to_le_bytes());
        data[16..24].copy_from_slice(&0x30200u64.to_le_bytes());
        data[40..48].copy_from_slice(&64u64.to_le_bytes());
        data[48..56].copy_from_slice(&65536u64.to_le_bytes());
        inspect(&bytes, AARCH64).unwrap();
        // The byte intervals are disjoint but Linux maps entire pages.
        bytes[192..200].copy_from_slice(&0x20200u64.to_le_bytes());
        assert!(inspect(&bytes, AARCH64).is_err());
    }

    #[test]
    fn entry_needs_a_full_instruction_and_exactly_one_stack_header() {
        let mut bytes = image(AARCH64);
        // The executable segment still maps the entry, but only three of its four
        // instruction bytes are present in the file.
        bytes[96..104].copy_from_slice(&0x103u64.to_le_bytes());
        assert_eq!(
            inspect(&bytes, AARCH64),
            Err("ELF needs a file-backed entry point and a non-executable stack"),
        );
        bytes[18..20].copy_from_slice(&X86_64.to_le_bytes());
        inspect(&bytes, X86_64).unwrap();

        bytes[56..58].copy_from_slice(&3u16.to_le_bytes());
        bytes[176..180].copy_from_slice(&4u32.to_le_bytes()); // A PT_NOTE may accompany PT_GNU_STACK.
        inspect(&bytes, X86_64).unwrap();
        bytes[176..180].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
        bytes[180..184].copy_from_slice(&6u32.to_le_bytes());
        assert_eq!(inspect(&bytes, X86_64), Err("invalid or executable ELF stack"));
        bytes[120..124].copy_from_slice(&0u32.to_le_bytes());
        bytes[176..180].copy_from_slice(&0u32.to_le_bytes());
        assert_eq!(
            inspect(&bytes, X86_64),
            Err("ELF needs a file-backed entry point and a non-executable stack"),
        );
    }

    #[test]
    fn unstripped_images_need_a_bounded_section_table() {
        let mut bytes = image(AARCH64);
        bytes[40..48].copy_from_slice(&384u64.to_le_bytes());
        bytes[58..60].copy_from_slice(&64u16.to_le_bytes());
        bytes[60..62].copy_from_slice(&2u16.to_le_bytes());
        bytes[452..456].copy_from_slice(&1u32.to_le_bytes()); // SHT_PROGBITS
        inspect(&bytes, AARCH64).unwrap();
        bytes[62..64].copy_from_slice(&2u16.to_le_bytes());
        assert_eq!(
            inspect(&bytes, AARCH64),
            Err("invalid ELF section header table"),
        );
        bytes[62..64].fill(0);
        bytes[40..48].copy_from_slice(&385u64.to_le_bytes());
        assert_eq!(
            inspect(&bytes, AARCH64),
            Err("ELF header table exceeds file bounds"),
        );
    }

    fn object(machine: u16) -> Vec<u8> {
        let mut bytes = vec![0; 512];
        bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        bytes[16..18].copy_from_slice(&1u16.to_le_bytes());
        bytes[18..20].copy_from_slice(&machine.to_le_bytes());
        bytes[40..48].copy_from_slice(&64u64.to_le_bytes());
        bytes[58..60].copy_from_slice(&64u16.to_le_bytes());
        bytes[60..62].copy_from_slice(&3u16.to_le_bytes());
        let symtab = &mut bytes[128..192];
        symtab[4..8].copy_from_slice(&2u32.to_le_bytes());
        symtab[24..32].copy_from_slice(&256u64.to_le_bytes());
        symtab[32..40].copy_from_slice(&48u64.to_le_bytes());
        symtab[40..44].copy_from_slice(&2u32.to_le_bytes());
        symtab[56..64].copy_from_slice(&24u64.to_le_bytes());
        let strtab = &mut bytes[192..256];
        strtab[4..8].copy_from_slice(&3u32.to_le_bytes());
        strtab[24..32].copy_from_slice(&304u64.to_le_bytes());
        strtab[32..40].copy_from_slice(&32u64.to_le_bytes());
        bytes[280..284].copy_from_slice(&1u32.to_le_bytes());
        bytes[284] = 0x10; // STB_GLOBAL | STT_NOTYPE
        bytes[305..312].copy_from_slice(b"memcpy\0");
        bytes
    }

    #[test]
    fn only_services_objects_can_import_the_embedded_runtime_abi() {
        for machine in [X86_64, AARCH64] {
            for name in ["mk_os_steady_ms", "mk_os_random", "mk_os_random_extra", "mk_", "getpid", "mi_malloc"] {
                let mut bytes = object(machine);
                bytes[305..336].fill(0);
                bytes[305..305 + name.len()].copy_from_slice(name.as_bytes());
                assert!(inspect_object(&bytes, machine).is_err(), "{name}");
                assert_eq!(inspect_services_object(&bytes, machine).is_ok(), matches!(name, "mk_os_steady_ms" | "mk_os_random"), "{name}");
            }
        }
    }

    #[test]
    fn generated_object_imports_are_checked_before_static_linking() {
        let mut bytes = object(X86_64);
        inspect_object(&bytes, X86_64).unwrap();
        bytes[305..312].copy_from_slice(b"getpid\0");
        assert!(inspect_object(&bytes, X86_64).is_err());
        bytes[305..317].copy_from_slice(b"__cpu_model\0");
        inspect_object(&bytes, X86_64).unwrap();
        bytes[18..20].copy_from_slice(&AARCH64.to_le_bytes());
        assert!(inspect_object(&bytes, AARCH64).is_err());
    }

    #[test]
    fn elf_object_symbols_need_a_unique_table_and_bounded_names() {
        let clean = object(AARCH64);
        for (offset, value, diagnostic) in [
            (132, 1u32.to_le_bytes(), "missing ELF symbol table"),
            (196, 2u32.to_le_bytes(), "unexpected ELF symbol table"),
            (184, 16u32.to_le_bytes(), "unexpected ELF symbol table"),
            (168, 3u32.to_le_bytes(), "missing ELF symbol string table"),
            (216, 512u32.to_le_bytes(), "ELF section exceeds file bounds"),
            (160, 47u32.to_le_bytes(), "malformed ELF symbol table"),
            (256, 1u32.to_le_bytes(), "malformed ELF symbol table"),
            (280, 33u32.to_le_bytes(), "invalid ELF symbol name offset"),
        ] {
            let mut changed = clean.clone();
            changed[offset..offset + value.len()].copy_from_slice(&value);
            assert_eq!(
                inspect_object(&changed, AARCH64),
                Err(diagnostic),
                "field at {offset}",
            );
        }
        let mut unterminated = clean;
        unterminated[305..336].fill(b'a');
        assert_eq!(inspect_object(&unterminated, AARCH64), Err("unterminated ELF symbol name"));
    }

    #[test]
    fn defined_absolute_symbols_are_not_undefined_imports() {
        let mut bytes = object(X86_64);
        bytes[305..312].copy_from_slice(b"getpid\0");
        bytes[286..288].copy_from_slice(&0xfff1u16.to_le_bytes()); // SHN_ABS
        bytes[288..296].copy_from_slice(&7u64.to_le_bytes());
        inspect_object(&bytes, X86_64).unwrap();

        bytes[286..288].fill(0); // SHN_UNDEF
        assert_eq!(
            inspect_object(&bytes, X86_64),
            Err("generated Linux object references an unsupported external symbol"),
        );
    }
}
