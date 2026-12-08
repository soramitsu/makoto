//! Open the entry itself and retain directory handles while resolving child names.
//! Denying delete sharing prevents a checked directory from being renamed away.
use std::fs::{File, OpenOptions};
use std::io;
use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

const OPEN_REPARSE_POINT: u32 = 0x0020_0000;
const BACKUP_SEMANTICS: u32 = 0x0200_0000;
const REPARSE_POINT: u32 = 0x400;
const SHARE_READ_WRITE: u32 = 3;

fn open(path: &Path, directory: bool) -> io::Result<File> {
    let file = OpenOptions::new()
        .read(true)
        .share_mode(SHARE_READ_WRITE)
        .custom_flags(OPEN_REPARSE_POINT | BACKUP_SEMANTICS)
        .open(path)?;
    let metadata = file.metadata()?;
    if metadata.file_attributes() & REPARSE_POINT != 0
        || if directory {
            !metadata.is_dir()
        } else {
            !metadata.is_file()
        }
    {
        return Err(io::Error::other(format!(
            "unexpected file type at {}",
            path.display()
        )));
    }
    Ok(file)
}

pub fn regular(path: &Path) -> io::Result<File> {
    open(path, false)
}

/// Win32 treats device names, alternate data streams and some trailing characters
/// specially even when a caller appends them to an absolute directory.
pub fn check_component(name: &str) -> io::Result<()> {
    let stem = name
        .split('.')
        .next()
        .unwrap_or("")
        .trim_end_matches(' ')
        .to_ascii_uppercase();
    let device = matches!(
        stem.as_str(),
        "CON" | "PRN" | "AUX" | "NUL" | "CONIN$" | "CONOUT$"
    ) || ["COM", "LPT"].iter().any(|prefix| {
        stem.strip_prefix(prefix).is_some_and(|suffix| {
            matches!(
                suffix,
                "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" | "¹" | "²" | "³"
            )
        })
    });
    if name.is_empty()
        || name.ends_with(['.', ' '])
        || device
        || name.chars().any(|c| c < ' ' || r#"<>:"/\|?*"#.contains(c))
    {
        return Err(io::Error::other(format!(
            "invalid Windows file name {name:?}"
        )));
    }
    Ok(())
}

pub struct Directory {
    path: PathBuf,
    _handles: Vec<File>,
}

impl Directory {
    pub fn open(path: &Path) -> io::Result<Self> {
        let path = std::path::absolute(path)?;
        let mut handles = Vec::new();
        for parent in path.ancestors().collect::<Vec<_>>().into_iter().rev() {
            handles.push(open(parent, true)?);
        }
        Ok(Self {
            path,
            _handles: handles,
        })
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn child(&self, name: &str) -> io::Result<Self> {
        check_component(name)?;
        Self::open(&self.path.join(name))
    }
}
