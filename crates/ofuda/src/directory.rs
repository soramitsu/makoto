//! Directory handles shared by source snapshots and evidence bundles.
#[cfg(unix)]
use rustix::fs::{open, openat, statat, AtFlags, Dir, FileType, Mode, OFlags};
#[cfg(unix)]
use std::ffi::OsStr;
use std::ffi::OsString;
use std::{fs, io, path::Path};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    File,
    Directory,
    Symlink,
    Other,
}

fn component(name: &str) -> io::Result<()> {
    #[cfg(windows)]
    makoto_base::windows_fs::check_component(name)?;
    if matches!(name, "" | "." | "..") || name.contains('/') {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected one directory entry",
        ));
    }
    Ok(())
}

/// Keep enumeration and object I/O on the same directory. Unix opens children
/// relative to this descriptor. Windows holds the path against renames.
pub(crate) struct Directory {
    #[cfg(unix)]
    handle: fs::File,
    #[cfg(windows)]
    handle: makoto_base::windows_fs::Directory,
}

impl Directory {
    pub(crate) fn open(path: &Path) -> io::Result<Self> {
        #[cfg(unix)]
        let handle = open(
            path,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::empty(),
        )?
        .into();
        #[cfg(windows)]
        let handle = makoto_base::windows_fs::Directory::open(path)?;
        Ok(Self { handle })
    }

    /// The caller chooses the package root. As before, a Unix root path
    /// may be an alias. Everything below it must be opened without following links.
    pub(crate) fn package(path: &Path) -> io::Result<Self> {
        #[cfg(unix)]
        {
            let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC;
            Ok(Self {
                handle: open(path, flags, Mode::empty())?.into(),
            })
        }
        #[cfg(windows)]
        Self::open(path)
    }

    pub(crate) fn child(&self, name: &str) -> io::Result<Self> {
        component(name)?;
        #[cfg(unix)]
        let handle = openat(
            &self.handle,
            name,
            OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC | OFlags::NOFOLLOW,
            Mode::empty(),
        )?
        .into();
        #[cfg(windows)]
        let handle = self.handle.child(name)?;
        Ok(Self { handle })
    }

    #[cfg(unix)]
    pub(crate) fn entries(
        &self,
    ) -> io::Result<impl Iterator<Item = io::Result<(OsString, Kind)>> + '_> {
        use std::os::unix::ffi::OsStrExt;
        Ok(Dir::read_from(&self.handle)?.filter_map(move |entry| {
            let entry = match entry {
                Ok(entry) => entry,
                Err(e) => return Some(Err(e.into())),
            };
            let name = entry.file_name();
            if matches!(name.to_bytes(), b"." | b"..") {
                return None;
            }
            // Some filesystems and platforms do not supply a type in dirent.
            #[cfg(any(target_os = "linux", target_os = "macos"))]
            let kind = entry.file_type();
            #[cfg(not(any(target_os = "linux", target_os = "macos")))]
            let kind = FileType::Unknown;
            let kind = match kind {
                FileType::Unknown => statat(&self.handle, name, AtFlags::SYMLINK_NOFOLLOW)
                    .map(|s| FileType::from_raw_mode(s.st_mode))
                    .map_err(io::Error::from),
                kind => Ok(kind),
            };
            Some(kind.map(|kind| {
                let kind = match kind {
                    FileType::RegularFile => Kind::File,
                    FileType::Directory => Kind::Directory,
                    FileType::Symlink => Kind::Symlink,
                    _ => Kind::Other,
                };
                (OsStr::from_bytes(name.to_bytes()).to_owned(), kind)
            }))
        }))
    }

    #[cfg(windows)]
    pub(crate) fn entries(&self) -> io::Result<impl Iterator<Item = io::Result<(OsString, Kind)>>> {
        Ok(fs::read_dir(self.handle.path())?.map(|entry| {
            let entry = entry?;
            let ty = entry.file_type()?;
            let kind = if ty.is_symlink() {
                Kind::Symlink
            } else if ty.is_dir() {
                Kind::Directory
            } else if ty.is_file() {
                Kind::File
            } else {
                Kind::Other
            };
            Ok((entry.file_name(), kind))
        }))
    }

    pub(crate) fn open_file(&self, name: &str) -> io::Result<fs::File> {
        component(name)?;
        #[cfg(unix)]
        {
            let flags = OFlags::RDONLY
                | OFlags::NOFOLLOW
                | OFlags::NONBLOCK
                | OFlags::CLOEXEC
                | OFlags::NOCTTY;
            Ok(fs::File::from(openat(
                &self.handle,
                name,
                flags,
                Mode::empty(),
            )?))
        }
        #[cfg(windows)]
        makoto_base::windows_fs::regular(&self.handle.path().join(name))
    }

    pub(crate) fn create_file(&self, name: &str) -> io::Result<fs::File> {
        component(name)?;
        #[cfg(unix)]
        {
            let flags =
                OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC | OFlags::NOFOLLOW;
            Ok(fs::File::from(openat(
                &self.handle,
                name,
                flags,
                Mode::from_raw_mode(0o666),
            )?))
        }
        #[cfg(windows)]
        fs::File::create_new(self.handle.path().join(name))
    }
}
