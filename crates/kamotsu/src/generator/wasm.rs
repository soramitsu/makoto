//! Integer-only Wasm with two file operations over exact, in-memory package paths.
//! No WASI context, preopened directories, inherited environment or host processes.
use std::collections::BTreeMap;
use std::ops::Range;
use wasmi::{
    Caller, Config, EnforcedLimits, Engine, Error, Linker, Memory, Module, Store, StoreLimits,
    StoreLimitsBuilder,
};

pub(super) const MAX_TOOL_BYTES: usize = 8 * 1024 * 1024;
pub(super) const MAX_INPUT_BYTES: usize = 32 * 1024 * 1024;
const MAX_OUTPUT_BYTES: usize = 16 * 1024 * 1024;
const MAX_MEMORY_BYTES: usize = 32 * 1024 * 1024;
const MAX_IO_BYTES: usize = 64 * 1024 * 1024;
const FUEL: u64 = 50_000_000;

struct Files<'a> {
    inputs: &'a BTreeMap<String, Vec<u8>>,
    outputs: BTreeMap<String, Option<Vec<u8>>>,
    output_bytes: usize,
    io_left: usize,
    limits: StoreLimits,
}

fn memory(caller: &Caller<Files<'_>>) -> Result<Memory, Error> {
    caller
        .get_export("memory")
        .and_then(|v| v.into_memory())
        .ok_or_else(|| Error::new("generator must export memory"))
}

fn length(n: i32) -> Result<usize, Error> {
    usize::try_from(n).map_err(|_| Error::new("negative generator buffer length"))
}

fn range(ptr: i32, len: usize, available: usize) -> Result<Range<usize>, Error> {
    let start = ptr as u32 as usize;
    let end = start
        .checked_add(len)
        .filter(|&end| end <= available)
        .ok_or_else(|| Error::new("generator buffer is outside its linear memory"))?;
    Ok(start..end)
}

fn path(bytes: &[u8], ptr: i32, len: i32) -> Result<&str, Error> {
    let n = length(len)?;
    if n == 0 || n > 4096 {
        return Err(Error::new("generator path must be 1 to 4096 UTF-8 bytes"));
    }
    std::str::from_utf8(&bytes[range(ptr, n, bytes.len())?])
        .map_err(|_| Error::new("generator path is not UTF-8"))
}

fn charge(left: &mut usize, cost: usize) -> Result<(), Error> {
    *left = left
        .checked_sub(cost)
        .ok_or_else(|| Error::new("generator exceeded its file IO budget"))?;
    Ok(())
}

/// Returns the complete file size and copies its first min(capacity, size) bytes.
/// A zero-capacity read lets a generator query the required space.
fn read(
    mut caller: Caller<Files<'_>>,
    name: i32,
    name_len: i32,
    dst: i32,
    capacity: i32,
) -> Result<i32, Error> {
    let (bytes, files) = memory(&caller)?.data_and_store_mut(&mut caller);
    let name = path(bytes, name, name_len)?;
    let input = files
        .inputs
        .get(name)
        .ok_or_else(|| Error::new(format!("undeclared generator read: {name:?}")))?;
    let count = length(capacity)?.min(input.len());
    charge(&mut files.io_left, count + name.len())?;
    let dst = range(dst, count, bytes.len())?;
    bytes[dst].copy_from_slice(&input[..count]);
    // The aggregate input limit is below i32::MAX.
    Ok(input.len() as i32)
}

/// Replace one declared output in memory. A failing run discards all staged outputs.
fn write(
    mut caller: Caller<Files<'_>>,
    name: i32,
    name_len: i32,
    src: i32,
    size: i32,
) -> Result<i32, Error> {
    let (bytes, files) = memory(&caller)?.data_and_store_mut(&mut caller);
    let name = path(bytes, name, name_len)?;
    let output = files
        .outputs
        .get_mut(name)
        .ok_or_else(|| Error::new(format!("undeclared generator write: {name:?}")))?;
    let count = length(size)?;
    let src = range(src, count, bytes.len())?;
    let total = files.output_bytes - output.as_ref().map_or(0, Vec::len) + count;
    if total > MAX_OUTPUT_BYTES {
        return Err(Error::new("generator exceeded its output size limit"));
    }
    charge(&mut files.io_left, count + name.len())?;
    *output = Some(bytes[src].to_vec());
    files.output_bytes = total;
    Ok(size)
}

pub(super) fn run(
    tool: &[u8],
    inputs: &BTreeMap<String, Vec<u8>>,
    outputs: &[String],
) -> Result<BTreeMap<String, Vec<u8>>, String> {
    if tool.len() > MAX_TOOL_BYTES {
        return Err("generator exceeds the Wasm module size limit".into());
    }
    if inputs
        .values()
        .try_fold(0usize, |total, file| total.checked_add(file.len()))
        .is_none_or(|total| total > MAX_INPUT_BYTES)
    {
        return Err("generator exceeds the input size limit".into());
    }
    let mut config = Config::default();
    config
        .floats(false)
        .wasm_multi_memory(false)
        .consume_fuel(true)
        .enforced_limits(EnforcedLimits::strict());
    let engine = Engine::new(&config);
    let module = Module::new(&engine, tool).map_err(|e| format!("invalid generator Wasm: {e}"))?;
    let mut linker = Linker::new(&engine);
    linker
        .func_wrap("kamotsu", "read", read)
        .map_err(|e| e.to_string())?;
    linker
        .func_wrap("kamotsu", "write", write)
        .map_err(|e| e.to_string())?;

    let limits = StoreLimitsBuilder::new()
        .instances(1)
        .memories(1)
        .tables(1)
        .memory_size(MAX_MEMORY_BYTES)
        .table_elements(16_384)
        .trap_on_grow_failure(true)
        .build();
    let files = Files {
        inputs,
        outputs: outputs.iter().map(|name| (name.clone(), None)).collect(),
        output_bytes: 0,
        io_left: MAX_IO_BYTES,
        limits,
    };
    let mut store = Store::new(&engine, files);
    store.limiter(|files| &mut files.limits);
    store.set_fuel(FUEL).map_err(|e| e.to_string())?;
    let instance = linker
        .instantiate(&mut store, &module)
        .map_err(|e| format!("cannot instantiate generator: {e}"))?
        .ensure_no_start(&mut store)
        .map_err(|e| format!("invalid generator entry point: {e}"))?;
    instance
        .get_memory(&store, "memory")
        .ok_or("generator must export memory")?;
    instance
        .get_typed_func::<(), ()>(&store, "generate")
        .map_err(|e| format!("generator must export generate() with no result: {e}"))?
        .call(&mut store, ())
        .map_err(|e| format!("generator stopped: {e}"))?;
    store
        .into_data()
        .outputs
        .into_iter()
        .map(|(name, bytes)| {
            let bytes =
                bytes.ok_or_else(|| format!("generator did not write declared output {name:?}"))?;
            Ok((name, bytes))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    const PROBE: &[u8] = include_bytes!("../../tests/fixtures/generator/copy.wasm");

    fn execute(input: &str, output: &str) -> Result<BTreeMap<String, Vec<u8>>, String> {
        run(
            PROBE,
            &BTreeMap::from([(input.into(), b"copied".to_vec())]),
            &[output.into()],
        )
    }

    #[test]
    fn declared_read_and_write_return_exact_bytes() {
        assert_eq!(
            execute("input.txt", "src/out.mkt").unwrap()["src/out.mkt"],
            b"copied"
        );
    }

    #[test]
    fn undeclared_read_traps_in_the_guest() {
        let err = execute("other.txt", "src/out.mkt").unwrap_err();
        assert!(
            err.contains("undeclared generator read: \"input.txt\""),
            "{err}"
        );
    }

    #[test]
    fn undeclared_write_traps_in_the_guest() {
        let err = execute("input.txt", "src/other.mkt").unwrap_err();
        assert!(
            err.contains("undeclared generator write: \"src/out.mkt\""),
            "{err}"
        );
    }

    #[test]
    fn only_the_two_file_imports_are_linked() {
        let mut altered = PROBE.to_vec();
        let at = altered.windows(4).position(|s| s == b"read").unwrap();
        altered[at..at + 4].copy_from_slice(b"open");
        let err = run(&altered, &BTreeMap::new(), &[]).unwrap_err();
        assert!(err.contains("instantiate") && err.contains("open"), "{err}");
    }
}
