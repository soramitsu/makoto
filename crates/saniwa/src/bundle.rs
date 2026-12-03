//! The content-addressed A2 evidence directory. Objects are published atomically.
use crate::evidence::MAX_EVIDENCE_BYTES;
use crate::process::{io_error, read_regular, Scratch};
use crate::{error, Evidence};
use makoto_base::{digest, Diagnostic, Digest, DigestKind};
use std::{fs, path::Path};

pub fn read(dir: &Path, expected: Digest) -> Result<Evidence, Diagnostic> {
    if !fs::symlink_metadata(dir).map_err(io_error)?.is_dir() {
        return Err(error("W0009", "expected an evidence directory"));
    }
    let bytes = read_regular(&dir.join(expected.to_hex()), MAX_EVIDENCE_BYTES)?;
    if digest(DigestKind::Evidence, &bytes) != expected {
        return Err(error("W0103", "evidence file digest mismatch"));
    }
    Evidence::decode(&bytes)
}

pub fn write(dir: &Path, evidence: &Evidence) -> Result<Digest, Diagnostic> {
    fs::create_dir_all(dir).map_err(io_error)?;
    if !fs::symlink_metadata(dir).map_err(io_error)?.is_dir() {
        return Err(error("W0009", "expected an evidence directory"));
    }
    let bytes = evidence.encode()?;
    let id = digest(DigestKind::Evidence, &bytes);
    let stage = Scratch::new(dir)?;
    let temp = stage.path().join("object");
    fs::write(&temp, bytes).map_err(io_error)?;
    match fs::hard_link(temp, dir.join(id.to_hex())) {
        Ok(()) => Ok(id),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => read(dir, id).map(|_| id),
        Err(e) => Err(io_error(e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn interning_and_authentication() {
        let scratch = Scratch::new(&std::env::temp_dir()).unwrap();
        let dir = scratch.path().join("sample.evidence");
        let e = Evidence::decode(include_bytes!("../tests/wire/true-intro.json")).unwrap();
        let id = write(&dir, &e).unwrap();
        assert_eq!(write(&dir, &e).unwrap(), id);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
        assert_eq!(read(&dir, id).unwrap(), e);
        let file = dir.join(id.to_hex());
        fs::write(&file, b"x").unwrap();
        assert_eq!(read(&dir, id).unwrap_err().code, "W0103");
        assert!(write(&dir, &e).is_err());
        #[cfg(unix)]
        {
            fs::remove_file(&file).unwrap();
            let target = scratch.path().join("real");
            fs::write(&target, e.encode().unwrap()).unwrap();
            std::os::unix::fs::symlink(target, &file).unwrap();
            assert!(read(&dir, id).is_err());
        }
    }
}
