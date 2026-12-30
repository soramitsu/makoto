//! Native outputs are internal build products. A user-facing input may be a
//! link to a published artifact, but the backend always stages regular files.
use std::fs::File;
use std::io::{self, Read};
use std::path::Path;

pub(crate) fn open(path: &Path) -> io::Result<File> {
    #[cfg(unix)]
    {
        use rustix::fs::{open, Mode, OFlags};
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC | OFlags::NOCTTY;
        let file = File::from(open(path, flags, Mode::empty())?);
        if !file.metadata()?.is_file() {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
        }
        Ok(file)
    }
    #[cfg(windows)]
    with_input(path, Ok)
}

#[cfg(windows)]
pub(crate) fn with_input<T>(path: &Path, read: impl FnOnce(File) -> io::Result<T>) -> io::Result<T> {
    use crate::windows_fs::{check_component, regular, Directory};

    let name = path.file_name().and_then(|n| n.to_str())
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "expected a file name"))?;
    check_component(name)?;
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let dir = Directory::open(parent)?;
    read(regular(&dir.path().join(name))?)
}

/// Bound the read by the size measured by the backend, even if the file grows
/// after opening. The caller checks the digest when binding the certificate.
pub(crate) fn read_built(path: &Path, size: u64) -> io::Result<Vec<u8>> {
    let file = open(path)?;
    let changed = || io::Error::new(io::ErrorKind::InvalidData, "built artifact changed size");
    if file.metadata()?.len() != size {
        return Err(changed());
    }
    let mut bytes = Vec::new();
    let limit = size.checked_add(1).ok_or_else(changed)?;
    bytes.try_reserve_exact(usize::try_from(limit).map_err(|_| changed())?)
        .map_err(io::Error::other)?;
    file.take(limit).read_to_end(&mut bytes)?;
    if bytes.len() as u64 != size {
        return Err(changed());
    }
    Ok(bytes)
}

const ARTIFACT_CHUNK: usize = 256 * 1024;

/// Read at most one byte beyond the independently rebuilt artifact. The
/// presented file and certificate control neither the allocation nor the limit.
pub(crate) fn difference(mut input: impl Read, rebuilt: &[u8]) -> io::Result<Option<String>> {
    let mut buffer = vec![0u8; ARTIFACT_CHUNK.min(rebuilt.len() + 1)];
    let mut offset = 0;
    loop {
        let remaining = &rebuilt[offset..];
        let limit = buffer.len().min(remaining.len() + 1);
        let n = match input.read(&mut buffer[..limit]) {
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            result => result?,
        };
        let common = n.min(remaining.len());
        let chunk = &buffer[..common];
        if chunk != &remaining[..common] {
            let i = chunk.iter().zip(remaining).position(|(a, b)| a != b)
                .expect("unequal byte slices of the same length");
            return Ok(Some(format!("first differing byte at offset {}", offset + i)));
        }
        if n == 0 && remaining.is_empty() {
            return Ok(None);
        }
        if n == 0 || n > remaining.len() {
            return Ok(Some("the lengths differ".to_string()));
        }
        offset += n;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::WorkDir;

    #[test]
    fn built_bytes_must_match_the_measured_size() {
        let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
        let path = dir.path().join("test");
        std::fs::write(&path, b"abc").unwrap();
        assert_eq!(read_built(&path, 3).unwrap(), b"abc");
        for size in [0, 2, 4, u64::MAX] {
            assert_eq!(read_built(&path, size).unwrap_err().kind(), io::ErrorKind::InvalidData);
        }
        std::fs::write(&path, b"").unwrap();
        assert_eq!(read_built(&path, 0).unwrap(), b"");
    }

    #[cfg(unix)]
    #[test]
    fn staged_inputs_are_private_regular_files() {
        use std::os::unix::fs::{symlink, PermissionsExt};
        let dir = WorkDir::create(&std::env::temp_dir()).unwrap();
        assert_eq!(dir.path().metadata().unwrap().permissions().mode() & 0o077, 0);
        let path = dir.path().join("program");
        let link = dir.path().join("link");
        std::fs::write(&path, b"abc").unwrap();
        symlink(&path, &link).unwrap();
        assert!(read_built(&link, 3).is_err());
        assert!(open(dir.path()).is_err());
        assert!(open(Path::new("/dev/null")).is_err());
    }

    #[test]
    fn artifact_comparison_checks_eof_and_reports_the_first_difference() {
        let rebuilt = vec![7; 2 * ARTIFACT_CHUNK];
        assert_eq!(difference(&[][..], &[]).unwrap(), None);
        assert_eq!(difference(&rebuilt[..], &rebuilt).unwrap(), None);
        let short = &rebuilt[1..];
        for (input, expected) in [(short, &rebuilt[..]), (&rebuilt[..], short)] {
            assert_eq!(difference(input, expected).unwrap().as_deref(), Some("the lengths differ"));
        }
        let mut changed = rebuilt.clone();
        changed[ARTIFACT_CHUNK] = 8;
        changed[ARTIFACT_CHUNK + 1] = 9;
        assert_eq!(
            difference(&changed[..], short).unwrap(),
            Some(format!("first differing byte at offset {ARTIFACT_CHUNK}")),
        );
        // Even if the file continues, only one extra byte is needed to reject it.
        let mut long = io::Cursor::new(&rebuilt);
        assert_eq!(difference(&mut long, &[7; 3]).unwrap().as_deref(), Some("the lengths differ"));
        assert_eq!(long.position(), 4);
    }

    #[test]
    fn artifact_comparison_handles_short_reads_and_propagates_io_errors() {
        let chunks = || (&b"abc"[..]).chain(&b"def"[..]);
        assert_eq!(difference(chunks(), b"abcdef").unwrap(), None);
        assert_eq!(difference(chunks(), b"abcdeg").unwrap().as_deref(), Some("first differing byte at offset 5"));

        struct Failed;
        impl Read for Failed {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("failed to check EOF"))
            }
        }
        assert!(difference(chunks().chain(Failed), b"abcdef").is_err());
    }
}
