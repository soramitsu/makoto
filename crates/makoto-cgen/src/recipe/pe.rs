//! Windows loader and linker input checks. The release recipe independently
//! rebuilds and compares every byte of the image.

pub(super) const ARM64: u16 = 0xaa64;
pub(super) const X86_64: u16 = 0x8664;

type Result<T> = std::result::Result<T, &'static str>;

fn bytes(data: &[u8], offset: usize, size: usize) -> Result<&[u8]> {
    data.get(offset..)
        .and_then(|tail| tail.get(..size))
        .ok_or("PE/COFF record exceeds file bounds")
}

fn u16_at(data: &[u8], offset: usize) -> Result<u16> {
    Ok(u16::from_le_bytes(bytes(data, offset, 2)?.try_into().unwrap()))
}

fn u32_at(data: &[u8], offset: usize) -> Result<u32> {
    Ok(u32::from_le_bytes(bytes(data, offset, 4)?.try_into().unwrap()))
}

fn section_table<'a>(data: &'a [u8], header: &[u8], start: usize) -> Result<&'a [u8]> {
    let count = usize::from(u16_at(header, 2)?);
    if count == 0 {
        return Err("empty PE/COFF section table");
    }
    bytes(data, start, count * 40)
}

fn machine_matches(header: &[u8], machine: u16) -> Result<()> {
    if !matches!(machine, ARM64 | X86_64) || u16_at(header, 0)? != machine {
        return Err("PE/COFF machine differs from selected target");
    }
    Ok(())
}

fn string_at(data: &[u8], offset: usize) -> Result<&[u8]> {
    let rest = data.get(offset..).ok_or("invalid string table offset")?;
    let end = rest
        .iter()
        .position(|&c| c == 0)
        .ok_or("unterminated PE/COFF name")?;
    Ok(&rest[..end])
}

fn allowed_external(name: &[u8], _machine: u16) -> bool {
    matches!(
        name,
        b"exit"
            | b"stdin"
            | b"stdout"
            | b"stderr"
            | b"memcpy"
            | b"memmove"
            | b"memset"
            | b"memcmp"
            | b"calloc"
            | b"free"
            | b"fwrite"
            | b"fflush"
            | b"fputs"
            | b"fgetc"
            | b"ferror"
            | b"__chkstk"
    )
}

fn allowed_import(name: &[u8]) -> bool {
    matches!(
        name,
        b"ExitProcess"
            | b"GetCommandLineW"
            | b"GetStdHandle"
            | b"WriteFile"
            | b"ReadFile"
            | b"GetLastError"
            | b"GetProcessHeap"
            | b"HeapAlloc"
            | b"HeapFree"
    )
}

pub(super) fn inspect_object(data: &[u8], machine: u16) -> Result<()> {
    inspect_coff(data, machine, false, false)
}

pub(super) fn inspect_services_object(data: &[u8], machine: u16) -> Result<()> {
    inspect_coff(data, machine, true, false)
}

pub(super) fn inspect_provider_object(data: &[u8], machine: u16) -> Result<()> {
    inspect_coff(data, machine, true, true)
}

fn inspect_coff(data: &[u8], machine: u16, services: bool, provider: bool) -> Result<()> {
    let header = bytes(data, 0, 20)?;
    machine_matches(header, machine)?;
    if u16_at(header, 16)? != 0 || u16_at(header, 18)? & 2 != 0 {
        return Err("expected a relocatable COFF object");
    }
    let sections = section_table(data, header, 20)?;
    let offset = u32_at(header, 8)? as usize;
    let count = u32_at(header, 12)? as usize;
    if offset < 20 + sections.len() || count == 0 {
        return Err("missing COFF symbol table");
    }
    let symbols = bytes(
        data,
        offset,
        count.checked_mul(18).ok_or("oversize COFF symbol table")?,
    )?;
    let str_offset = offset + symbols.len();
    let strings = bytes(data, str_offset, u32_at(data, str_offset)? as usize)?;
    for section in sections.chunks_exact(40) {
        let name = section[..8].split(|&c| c == 0).next().unwrap();
        let name = if let Some(long) = name.strip_prefix(b"/") {
            let offset: usize = std::str::from_utf8(long)
                .ok()
                .and_then(|n| n.parse().ok())
                .ok_or("invalid COFF section name")?;
            string_at(strings, offset)?
        } else {
            name
        };
        if name == b".drectve" {
            return Err("generated COFF object contains linker directives");
        }
    }
    let mut records = symbols;
    while !records.is_empty() {
        let symbol = bytes(records, 0, 18)?;
        let skip = (usize::from(symbol[17]) + 1) * 18;
        records = records
            .get(skip..)
            .ok_or("truncated COFF auxiliary symbol records")?;
        if u16_at(symbol, 12)? != 0 {
            continue;
        }
        let name = if u32_at(symbol, 0)? == 0 {
            string_at(strings, u32_at(symbol, 4)? as usize)?
        } else {
            symbol[..8].split(|&c| c == 0).next().unwrap()
        };
        if symbol[16] != 2
            || symbol[17] != 0
            || !(allowed_external(name, machine)
                || services && super::windows::services::allowed_external(name)
                || provider && super::windows::provider::allowed_external(name))
        {
            return Err("generated COFF object references an unsupported external symbol");
        }
    }
    Ok(())
}

struct Section<'a> {
    start: u32,
    size: u32,
    raw: &'a [u8],
    executable: bool,
}

struct Image<'a> {
    sections: Vec<Section<'a>>,
}

impl Image<'_> {
    // Follow only RVAs backed by initialized bytes in exactly one loaded section.
    fn at(&self, rva: u32) -> Result<&[u8]> {
        for section in &self.sections {
            if let Some(within) = rva.checked_sub(section.start).filter(|&n| n < section.size) {
                let active = section.raw.len().min(section.size as usize);
                return section.raw[..active]
                    .get(within as usize..)
                    .ok_or("PE RVA refers to zero-fill");
            }
        }
        Err("PE RVA outside loaded sections")
    }

    fn imports(&self, opt: &[u8], services: bool, provider: bool) -> Result<()> {
        let (base, size) = directory(opt, 1)?;
        let (iat, iat_size) = directory(opt, 12)?;
        if base == 0 && size == 0 && iat == 0 && iat_size == 0 {
            return Ok(());
        }
        let descriptors = bytes(self.at(base)?, 0, size as usize)?;
        let mut slots = bytes(self.at(iat)?, 0, iat_size as usize)?;
        let mut slot_rva = iat;
        let mut rows = descriptors.chunks_exact(20);
        let terminator = rows.next_back().ok_or("empty PE imports")?;
        if !rows.remainder().is_empty() || terminator != [0; 20] {
            return Err("invalid PE import descriptor terminator");
        }
        for row in rows {
            if u32_at(row, 4)? != 0 || u32_at(row, 8)? != 0 || u32_at(row, 16)? != slot_rva {
                return Err("bound, forwarded, or noncontiguous PE import descriptor");
            }
            let dll = string_at(self.at(u32_at(row, 12)?)?, 0)?;
            if !services && !dll.eq_ignore_ascii_case(b"kernel32.dll") {
                return Err("unsupported Windows DLL");
            }
            let lookup = self.at(u32_at(row, 0)?)?;
            if lookup.starts_with(&[0; 8]) {
                return Err("empty PE import descriptor");
            }
            let mut entries = lookup.chunks_exact(8);
            loop {
                let thunk = entries.next().ok_or("unterminated PE import table")?;
                if bytes(slots, 0, 8)? != thunk {
                    return Err("PE import address and lookup tables differ");
                }
                slots = &slots[8..];
                slot_rva = slot_rva.checked_add(8).ok_or("PE import address overflow")?;
                let rva = u64::from_le_bytes(thunk.try_into().unwrap());
                if rva == 0 {
                    break;
                }
                let rva = u32::try_from(rva).map_err(|_| "ordinal or invalid PE import")?;
                let name = string_at(self.at(rva)?, 2)?;
                if !(dll.eq_ignore_ascii_case(b"kernel32.dll") && allowed_import(name)
                    || services && super::windows::services::allowed_import(dll, name)
                    || provider && super::windows::provider::allowed_import(dll, name))
                {
                    return Err("unsupported Windows DLL or imported symbol");
                }
            }
        }
        if !slots.is_empty() {
            return Err("unexpected entries in PE import address table");
        }
        Ok(())
    }
}

fn directory(opt: &[u8], index: usize) -> Result<(u32, u32)> {
    Ok((u32_at(opt, 112 + index * 8)?, u32_at(opt, 116 + index * 8)?))
}

pub(super) fn inspect(data: &[u8], machine: u16) -> Result<()> {
    inspect_image(data, machine, false, false)
}

pub(super) fn inspect_services(data: &[u8], machine: u16) -> Result<()> {
    inspect_image(data, machine, true, false)
}

pub(super) fn inspect_provider(data: &[u8], machine: u16) -> Result<()> {
    inspect_image(data, machine, true, true)
}

fn inspect_image(data: &[u8], machine: u16, services: bool, provider: bool) -> Result<()> {
    if !data.starts_with(b"MZ") {
        return Err("expected a DOS signature before PE header");
    }
    let nt = u32_at(data, 60)? as usize;
    if nt < 64 || bytes(data, nt, 4)? != b"PE\0\0" {
        return Err("missing PE signature");
    }
    let header = bytes(data, nt + 4, 20)?;
    machine_matches(header, machine)?;
    if u32_at(header, 4)? != 0 || u16_at(header, 18)? & 0x2002 != 2 || u16_at(header, 16)? != 240 {
        return Err("expected deterministic PE32+ executable header");
    }
    let opt = bytes(data, nt + 24, 240)?;
    if u16_at(opt, 0)? != 0x20b
        || u16_at(opt, 68)? != 3
        || u16_at(opt, 70)? & 0x140 != 0x140
        || u32_at(opt, 32)? != 4096
        || u32_at(opt, 36)? != 512
        || u32_at(opt, 108)? != 16
    {
        return Err("expected an ASLR and NX compatible PE32+ console image");
    }
    let end_headers = u32_at(opt, 60)? as usize;
    let start_sections = nt + 24 + opt.len();
    let headers = section_table(data, header, start_sections)?;
    if end_headers < start_sections + headers.len() || end_headers > data.len() || end_headers % 512 != 0 {
        return Err("incorrect PE header extent");
    }
    let mut image = Image { sections: Vec::new() };
    let mut last_file = end_headers;
    let mut last_memory = end_headers as u32;
    let entry = u32_at(opt, 16)?;
    let mut found_entry = false;
    for section in headers.chunks_exact(40) {
        let size = u32_at(section, 8)?;
        let start = u32_at(section, 12)?;
        let raw_size = u32_at(section, 16)? as usize;
        let offset = u32_at(section, 20)? as usize;
        let flags = u32_at(section, 36)?;
        let executable = flags & 0x20000000 != 0;
        if flags & 0x40000000 == 0
            || (executable && flags & 0x80000000 != 0)
            || start % 4096 != 0
            || start < last_memory
            || raw_size % 512 != 0
            || size == 0
        {
            return Err("invalid PE section layout or permissions");
        }
        last_memory = start
            .checked_add(size.max(raw_size as u32))
            .ok_or("PE virtual section wraps")?;
        let raw = if raw_size == 0 {
            &[]
        } else {
            if offset % 512 != 0 || offset < last_file {
                return Err("overlapping or unaligned PE file sections");
            }
            let raw = bytes(data, offset, raw_size)?;
            last_file = offset + raw.len();
            raw
        };
        if executable
            && entry
                .checked_sub(start)
                .is_some_and(|i| i < size && (i as usize) < raw.len())
        {
            found_entry = true;
        }
        image.sections.push(Section {
            start,
            size,
            raw,
            executable,
        });
    }
    if last_file != data.len()
        || last_memory.checked_next_multiple_of(4096) != Some(u32_at(opt, 56)?)
        || !found_entry
        || machine == ARM64 && entry % 4 != 0
    {
        return Err("inconsistent PE image size or entry point");
    }
    for index in 0..16 {
        let (address, len) = directory(opt, index)?;
        if address != 0 || len != 0 {
            // Static CRT load configuration. Its size field must match the directory.
            let load_config = provider && index == 10 && len == 0x140
                && u32_at(image.at(address)?, 0)? == len;
            if !(matches!(index, 1 | 3 | 5 | 12) || load_config) || len == 0 {
                return Err("unsupported PE data directory");
            }
            if image
                .sections
                .iter()
                .any(|s| s.executable && address.checked_sub(s.start).is_some_and(|n| n < s.size))
            {
                return Err("PE loader directory in executable section");
            }
            bytes(image.at(address)?, 0, len as usize)?;
        }
    }
    image.imports(opt, services, provider)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn put16(data: &mut [u8], offset: usize, value: u16) {
        data[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
    }

    fn put32(data: &mut [u8], offset: usize, value: u32) {
        data[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }

    fn image(machine: u16) -> Vec<u8> {
        let mut data = vec![0; 1536];
        data[..2].copy_from_slice(b"MZ");
        put32(&mut data, 60, 64);
        data[64..68].copy_from_slice(b"PE\0\0");
        let header = &mut data[68..88];
        put16(header, 0, machine);
        put16(header, 2, 2);
        put16(header, 16, 240);
        put16(header, 18, 0x22);
        let opt = &mut data[88..328];
        put16(opt, 0, 0x20b);
        put32(opt, 16, 0x1000);
        put32(opt, 32, 4096);
        put32(opt, 36, 512);
        put32(opt, 56, 12288);
        put32(opt, 60, 512);
        put16(opt, 68, 3);
        put16(opt, 70, 0x8160);
        put32(opt, 108, 16);
        put32(opt, 120, 0x2000);
        put32(opt, 124, 40);
        put32(opt, 208, 0x2040);
        put32(opt, 212, 16);
        for (offset, start, raw, flags) in [(328, 0x1000, 512, 0x60000020), (368, 0x2000, 1024, 0x40000040)] {
            let section = &mut data[offset..offset + 40];
            put32(section, 8, 128);
            put32(section, 12, start);
            put32(section, 16, 512);
            put32(section, 20, raw);
            put32(section, 36, flags);
        }
        let imports = &mut data[1024..];
        put32(imports, 0, 0x2030);
        put32(imports, 12, 0x2050);
        put32(imports, 16, 0x2040);
        put32(imports, 0x30, 0x2060);
        put32(imports, 0x40, 0x2060);
        imports[0x50..0x5c].copy_from_slice(b"KERNEL32.dll");
        imports[0x62..0x6d].copy_from_slice(b"ExitProcess");
        data
    }

    #[test]
    fn windows_provider_load_configuration_is_separate_from_freestanding_images() {
        for machine in [ARM64, X86_64] {
            let mut data = image(machine);
            put32(&mut data, 368 + 8, 512);
            put32(&mut data, 88 + 112 + 10 * 8, 0x2080);
            put32(&mut data, 88 + 116 + 10 * 8, 0x140);
            put32(&mut data, 1024 + 0x80, 0x140);
            inspect_provider(&data, machine).unwrap();
            assert!(inspect_services(&data, machine).is_err());
            assert!(inspect(&data, machine).is_err());
            put32(&mut data, 1024 + 0x80, 0x130);
            assert!(inspect_provider(&data, machine).is_err());
            put32(&mut data, 1024 + 0x80, 0x140);
            put32(&mut data, 88 + 112 + 10 * 8, 0x1000);
            assert!(inspect_provider(&data, machine).is_err());
        }
    }

    #[test]
    fn checks_windows_loader_policy_for_each_machine() {
        for machine in [ARM64, X86_64] {
            let clean = image(machine);
            inspect(&clean, machine).unwrap();
            for length in 0..clean.len() {
                assert!(inspect(&clean[..length], machine).is_err());
            }
            for (offset, value) in [
                (72, 1),                     // Timestamp
                (88 + 16, 0x2000),           // Entry in data
                (328 + 36, 0xe0000020),      // Writable code
                (368 + 12, 0x1000),          // Overlapping sections
                (1024, 0xffff_ffff),         // Unmapped lookup table
                (1024 + 0x40, 0x2062),       // Mismatched IAT
                (1024 + 0x50, 0),            // Different DLL
                (1024 + 0x62, 0),            // Different imported symbol
            ] {
                let mut changed = clean.clone();
                put32(&mut changed, offset, value);
                assert!(
                    inspect(&changed, machine).is_err(),
                    "unexpected acceptance at {offset}"
                );
            }
            let mut ordinal = clean.clone();
            ordinal[1024 + 0x37] = 0x80;
            ordinal[1024 + 0x47] = 0x80;
            assert!(inspect(&ordinal, machine).is_err());
        }
        assert!(inspect(&image(ARM64), X86_64).is_err());
    }

    #[test]
    fn import_descriptors_and_thunks_must_consume_the_address_table() {
        const OPTIONAL_HEADER: usize = 88;
        const IMPORT_SECTION: usize = 1024;
        let clean = image(X86_64);
        for (offset, value, diagnostic) in [
            (OPTIONAL_HEADER + 124, 19, "empty PE imports"),
            (IMPORT_SECTION + 20, 0x2030, "invalid PE import descriptor terminator"),
            (IMPORT_SECTION + 4, 1, "bound, forwarded, or noncontiguous PE import descriptor"),
            (IMPORT_SECTION + 8, 1, "bound, forwarded, or noncontiguous PE import descriptor"),
            (IMPORT_SECTION + 16, 0x2048, "bound, forwarded, or noncontiguous PE import descriptor"),
            (OPTIONAL_HEADER + 212, 24, "unexpected entries in PE import address table"),
        ] {
            let mut changed = clean.clone();
            put32(&mut changed, offset, value);
            assert_eq!(inspect(&changed, X86_64), Err(diagnostic), "field at {offset}");
        }

        // A valid lookup entry followed only by on-disk alignment bytes must not
        // borrow its null terminator from beyond the section's virtual extent.
        let mut changed = clean;
        put32(&mut changed, IMPORT_SECTION, 0x2078);
        put32(&mut changed, IMPORT_SECTION + 0x78, 0x2060);
        assert_eq!(inspect(&changed, X86_64), Err("unterminated PE import table"));
    }

    #[test]
    fn loader_directories_need_initialized_non_executable_bytes() {
        const OPTIONAL_HEADER: usize = 88;
        let mut clean = image(ARM64);
        let mut no_imports = clean.clone();
        no_imports[OPTIONAL_HEADER + 120..OPTIONAL_HEADER + 128].fill(0);
        no_imports[OPTIONAL_HEADER + 208..OPTIONAL_HEADER + 216].fill(0);
        inspect(&no_imports, ARM64).unwrap();

        let mut executable_directory = clean.clone();
        put32(&mut executable_directory, OPTIONAL_HEADER + 120, 0x1000);
        assert_eq!(
            inspect(&executable_directory, ARM64),
            Err("PE loader directory in executable section"),
        );

        // An in-bounds delay-import directory is still outside the known loader closure.
        let mut delay = clean.clone();
        put32(&mut delay, OPTIONAL_HEADER + 112 + 13 * 8, 0x2060);
        put32(&mut delay, OPTIONAL_HEADER + 116 + 13 * 8, 32);
        assert_eq!(inspect(&delay, ARM64), Err("unsupported PE data directory"));

        // A pure BSS section is valid to load but cannot supply import descriptors.
        put16(&mut clean, 70, 3);
        put32(&mut clean, OPTIONAL_HEADER + 56, 0x4000);
        let bss = &mut clean[408..448];
        bss[..4].copy_from_slice(b".bss");
        put32(bss, 8, 512);
        put32(bss, 12, 0x3000);
        put32(bss, 36, 0xc0000080);
        inspect(&clean, ARM64).unwrap();

        put32(&mut clean, OPTIONAL_HEADER + 120, 0x3004);
        assert_eq!(inspect(&clean, ARM64), Err("PE RVA refers to zero-fill"));
    }

    #[test]
    fn virtual_extent_and_file_backing_are_checked_separately() {
        let clean = image(ARM64);
        let mut wrapped = clean.clone();
        put32(&mut wrapped, 368 + 12, 0xfffff000);
        put32(&mut wrapped, 368 + 8, 0x2000);
        assert_eq!(inspect(&wrapped, ARM64), Err("PE virtual section wraps"));

        let mut overlapping = clean;
        put32(&mut overlapping, 368 + 20, 512);
        assert_eq!(inspect(&overlapping, ARM64), Err("overlapping or unaligned PE file sections"));
    }

    fn object(machine: u16) -> Vec<u8> {
        let mut object = vec![0; 96];
        put16(&mut object, 0, machine);
        put16(&mut object, 2, 1);
        put32(&mut object, 8, 60);
        put32(&mut object, 12, 1);
        object[20..25].copy_from_slice(b".text");
        object[60..66].copy_from_slice(b"fwrite");
        object[76] = 2; // External symbol.
        put32(&mut object, 78, 18);
        object
    }

    #[test]
    fn checks_generated_object_symbols_and_directives() {
        for machine in [ARM64, X86_64] {
            let mut obj = object(machine);
            inspect_object(&obj, machine).unwrap();
            obj[60..67].copy_from_slice(b"WinExec");
            assert!(inspect_object(&obj, machine).is_err());
            obj[60..68].fill(0);
            put32(&mut obj, 64, 4);
            obj[82..90].copy_from_slice(b"__chkstk");
            inspect_object(&obj, machine).unwrap();
            obj[20..28].copy_from_slice(b".drectve");
            assert!(inspect_object(&obj, machine).is_err());
        }
    }

    #[test]
    fn long_coff_section_names_cannot_hide_linker_directives() {
        let mut object = object(ARM64);
        object[20..28].fill(0);
        object[20..22].copy_from_slice(b"/4");
        object[82..91].copy_from_slice(b".text$run");
        inspect_object(&object, ARM64).unwrap();

        object[82..91].copy_from_slice(b".drectve\0");
        assert_eq!(
            inspect_object(&object, ARM64),
            Err("generated COFF object contains linker directives"),
        );
        object[21] = b'x';
        assert_eq!(inspect_object(&object, ARM64), Err("invalid COFF section name"));
    }

    #[test]
    fn coff_auxiliary_records_are_bounded_and_followed_by_symbols() {
        let mut object = object(X86_64);
        object[60..68].copy_from_slice(b".text\0\0\0");
        put16(&mut object, 72, 1);
        object[76] = 3; // Static section symbol.
        object[77] = 1; // One auxiliary section-definition record.
        assert_eq!(
            inspect_object(&object, X86_64),
            Err("truncated COFF auxiliary symbol records"),
        );

        object.resize(118, 0);
        put32(&mut object, 12, 3);
        object[78..96].fill(0);
        object[96..102].copy_from_slice(b"fwrite");
        object[112] = 2;
        put32(&mut object, 114, 4);
        inspect_object(&object, X86_64).unwrap();
        object[96..103].copy_from_slice(b"WinExec");
        assert_eq!(
            inspect_object(&object, X86_64),
            Err("generated COFF object references an unsupported external symbol"),
        );
    }
}
