"""Compare the freestanding services ABI with the installed Windows SDK."""

import argparse
import os
from pathlib import Path
import re
import subprocess


WINDOWS = Path(__file__).resolve().parents[3] / "crates/makoto-cgen/src/recipe/windows"
SDK = """\
#define WIN32_LEAN_AND_MEAN
#define _WIN32_WINNT 0x0A00
// The runtime passes one socket per set to select.
#define FD_SETSIZE 1
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <winternl.h>
#include <shellapi.h>
#include <aclapi.h>
#include <bcrypt.h>
"""

# Each entry pairs the implementation spelling with its SDK counterpart.
SCALARS = (
    ("DWORD", "DWORD"), ("WCHAR", "WCHAR"), ("HANDLE", "HANDLE"),
    ("int", "BOOL"), ("unsigned", "UINT"), ("long", "LONG"),
    ("uint8_t", "BYTE"), ("uint16_t", "WORD"), ("int64_t", "LARGE_INTEGER"),
    ("uint64_t", "ULONGLONG"), ("size_t", "SIZE_T"), ("uintptr_t", "SOCKET"),
)
RECORDS = (
    ("security_attributes", "SECURITY_ATTRIBUTES", (
        ("size", "nLength"), ("descriptor", "lpSecurityDescriptor"), ("inherit", "bInheritHandle"),
    )),
    ("acl", "ACL", (
        ("revision", "AclRevision"), ("reserved", "Sbz1"), ("size", "AclSize"),
        ("count", "AceCount"), ("pad", "Sbz2"),
    )),
    ("file_info", "BY_HANDLE_FILE_INFORMATION", (
        ("attributes", "dwFileAttributes"),
        ("times[0]", "ftCreationTime.dwLowDateTime"), ("times[1]", "ftCreationTime.dwHighDateTime"),
        ("times[2]", "ftLastAccessTime.dwLowDateTime"), ("times[3]", "ftLastAccessTime.dwHighDateTime"),
        ("times[4]", "ftLastWriteTime.dwLowDateTime"), ("times[5]", "ftLastWriteTime.dwHighDateTime"),
        ("volume", "dwVolumeSerialNumber"), ("size_hi", "nFileSizeHigh"), ("size_lo", "nFileSizeLow"),
        ("links", "nNumberOfLinks"), ("index_hi", "nFileIndexHigh"), ("index_lo", "nFileIndexLow"),
    )),
    ("basic_info", "FILE_BASIC_INFO", (
        ("created", "CreationTime"), ("accessed", "LastAccessTime"), ("modified", "LastWriteTime"),
        ("changed", "ChangeTime"), ("attributes", "FileAttributes"),
    )),
    ("file_overlapped", "OVERLAPPED", (
        ("internal", "Internal"), ("high", "InternalHigh"), ("offset", "Offset"),
        ("offset_high", "OffsetHigh"), ("event", "hEvent"),
    )),
    ("nt_name", "UNICODE_STRING", (("size", "Length"), ("cap", "MaximumLength"), ("data", "Buffer"))),
    ("nt_attributes", "OBJECT_ATTRIBUTES", (
        ("size", "Length"), ("root", "RootDirectory"), ("name", "ObjectName"), ("flags", "Attributes"),
        ("security", "SecurityDescriptor"), ("quality", "SecurityQualityOfService"),
    )),
    ("nt_io", "IO_STATUS_BLOCK", (("status", "Pointer"), ("info", "Information"))),
    ("directory_record", "FILE_FULL_DIR_INFO", (
        ("next", "NextEntryOffset"), ("index", "FileIndex"),
        ("times[0]", "CreationTime"), ("times[1]", "LastAccessTime"),
        ("times[2]", "LastWriteTime"), ("times[3]", "ChangeTime"),
        ("size", "EndOfFile"), ("allocation", "AllocationSize"), ("attributes", "FileAttributes"),
        ("name_bytes", "FileNameLength"), ("ea_size", "EaSize"), ("name[0]", "FileName[0]"),
    )),
    ("ws_data", "WSADATA", (
        ("version", "wVersion"), ("highest", "wHighVersion"), ("max_sockets", "iMaxSockets"),
        ("max_datagram", "iMaxUdpDg"), ("vendor", "lpVendorInfo"),
        ("description", "szDescription"), ("status", "szSystemStatus"),
    )),
    ("ws_address", "ADDRINFOEXW", (
        ("flags", "ai_flags"), ("family", "ai_family"), ("type", "ai_socktype"),
        ("protocol", "ai_protocol"), ("length", "ai_addrlen"), ("canonical", "ai_canonname"),
        ("address", "ai_addr"), ("blob", "ai_blob"), ("blob_size", "ai_bloblen"),
        ("provider", "ai_provider"), ("next", "ai_next"),
    )),
    ("ws_overlapped", "OVERLAPPED", (
        ("internal", "Internal"), ("high", "InternalHigh"), ("pointer", "Pointer"), ("event", "hEvent"),
    )),
    ("ws_set", "fd_set", (("count", "fd_count"), ("sockets", "fd_array"))),
    ("ws_time", "struct timeval", (("seconds", "tv_sec"), ("micros", "tv_usec"))),
)

# Capture literals at their use sites so a change to the runtime is observable.
# Each % is one integer literal. Require every expected occurrence to match.
LITERALS = (
    ("services.c", "WideCharToMultiByte(%, %, s,", 2, ("CP_UTF8", "WC_ERR_INVALID_CHARS")),
    ("services.c", "BCryptGenRandom(NULL, out, part, %)", 1, ("BCRYPT_USE_SYSTEM_PREFERRED_RNG",)),
    ("scheduler.h", "GetActiveProcessorCount(%)", 1, ("ALL_PROCESSOR_GROUPS",)),
    ("scheduler.h", "CreateThread(NULL, task_stack, run_task, t, %, NULL)", 1,
     ("STACK_SIZE_PARAM_IS_A_RESERVATION",)),
    ("scheduler.h", "if (status != %)", 1, ("WAIT_TIMEOUT",)),
    ("fs.h", "MultiByteToWideChar(%, %, (const char *)bytes,", 2, ("CP_UTF8", "MB_ERR_INVALID_CHARS")),
    ("fs.h", "OpenProcessToken(GetCurrentProcess(), %,", 1, ("TOKEN_QUERY",)),
    ("fs.h", "GetTokenInformation(token, %,", 1, ("TokenUser",)),
    ("fs.h", "a->user[%]", 2, ("__builtin_offsetof(TOKEN_USER, User.Sid) / sizeof(PSID)",)),
    ("fs.h", "access.user[%]", 1, ("__builtin_offsetof(TOKEN_USER, User.Sid) / sizeof(PSID)",)),
    ("fs.h", "InitializeSecurityDescriptor(a->descriptor, %)", 1, ("SECURITY_DESCRIPTOR_REVISION",)),
    ("fs.h", "InitializeAcl(a->permissions, sizeof a->permissions, %)", 1, ("ACL_REVISION",)),
    ("fs.h", "AddAccessAllowedAce(a->permissions, %, %,", 1, ("ACL_REVISION", "FILE_ALL_ACCESS")),
    ("fs.h", "SetSecurityDescriptorControl(a->descriptor, %, %)", 1, ("SE_DACL_PROTECTED", "SE_DACL_PROTECTED")),
    ("fs.h", "GetSecurityInfo(h, %, %,", 1, ("SE_FILE_OBJECT", "OWNER_SECURITY_INFORMATION | DACL_SECURITY_INFORMATION")),
    ("fs.h", "if (bytes[%] == %) continue;", 1,
     ("__builtin_offsetof(ACCESS_DENIED_ACE, Header.AceType)", "ACCESS_DENIED_ACE_TYPE")),
    ("fs.h", "bytes[%] != % || !EqualSid(bytes + %, user)", 1,
     ("__builtin_offsetof(ACCESS_ALLOWED_ACE, Header.AceType)", "ACCESS_ALLOWED_ACE_TYPE",
      "__builtin_offsetof(ACCESS_ALLOWED_ACE, SidStart)")),
    ("fs.h", "const DWORD read = %, write = %;", 1, ("GENERIC_READ", "GENERIC_WRITE")),
    ("fs.h", "DWORD disposition = mode == 3 ? % : create ? % : %;", 1,
     ("OPEN_ALWAYS", "CREATE_NEW", "OPEN_EXISTING")),
    ("fs.h", "mode == 3 || temporary ? 0 : %,", 1,
     ("FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE",)),
    ("fs.h", "CreateFileW(path, read, %, NULL,", 1,
     ("FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE",)),
    ("fs.h", "case %: return -30;", 1, ("ERROR_WRITE_PROTECT",)),
    ("fs.h", "case %: return -125;", 1, ("ERROR_OPERATION_ABORTED",)),
    ("fs.h", "DWORD flags = %;", 1, ("FILE_FLAG_OPEN_REPARSE_POINT",)),
    ("fs.h", "if (mode == 2) flags |= %;", 1, ("FILE_FLAG_BACKUP_SEMANTICS",)),
    ("fs.h", "if (mode != 2 && mode != 3) flags |= %;", 1, ("FILE_FLAG_OVERLAPPED",)),
    ("fs.h", "if (!temporary && (mode == 1 || mode == 5)) flags |= %;", 1, ("FILE_FLAG_WRITE_THROUGH",)),
    ("fs.h", "if (temporary) flags |= %;", 1, ("FILE_FLAG_DELETE_ON_CLOSE",)),
    ("fs.h", "GetFileType(h) != %)", 1, ("FILE_TYPE_DISK",)),
    ("fs.h", "const DWORD traverse = %;", 1, ("FILE_TRAVERSE | FILE_READ_ATTRIBUTES",)),
    ("fs.h", "const DWORD read_data = %;", 1, ("SYNCHRONIZE | FILE_READ_ATTRIBUTES | FILE_READ_DATA",)),
    ("fs.h", "const DWORD write_dir = %;", 1, ("GENERIC_WRITE",)),
    ("fs.h", "type != % && type != % && type != %", 1, ("DRIVE_REMOVABLE", "DRIVE_FIXED", "DRIVE_RAMDISK")),
    ("fs.h", "CreateFileW(root, traverse, %, NULL, %, %, NULL)", 1, (
        "FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE", "OPEN_EXISTING",
        "FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT")),
    ("fs.h", "parent, &component, %, NULL, NULL", 1, ("OBJ_DONT_REPARSE | OBJ_CASE_INSENSITIVE",)),
    ("fs.h", "DWORD options = %;", 1, ("FILE_OPEN_REPARSE_POINT",)),
    ("fs.h", "if (*end || mode == 7) options |= %;", 1, ("FILE_SYNCHRONOUS_IO_NONALERT",)),
    ("fs.h", "DWORD rights = *end ? traverse | % : read_data;", 1, ("SYNCHRONIZE",)),
    ("fs.h", "&attrs, &result, %, options)", 2, ("FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE",)),
    ("fs.h", "(info.attributes & %) || ((info.attributes & %)", 1,
     ("FILE_ATTRIBUTE_REPARSE_POINT", "FILE_ATTRIBUTE_DIRECTORY")),
    ("fs.h", "if (error == %) {", 1, ("ERROR_IO_PENDING",)),
    ("fs.h", "if (error == %) exit(1);", 1, ("ERROR_IO_INCOMPLETE",)),
    ("fs.h", "if (reading && error == %) return 0;", 1, ("ERROR_HANDLE_EOF",)),
    ("fs.h", "GetFileInformationByHandleEx(h, %, &times,", 1, ("FileBasicInfo",)),
    ("fs.h", "GetFileInformationByHandleEx((HANDLE)s->raw, %, batch->data,", 1, ("FileFullDirectoryInfo",)),
    ("net.h", "WSAStartup(%, &data)", 1, ("MAKEWORD(2, 2)",)),
    ("net.h", "MultiByteToWideChar(%, %, (const char *)host,", 1, ("CP_UTF8", "MB_ERR_INVALID_CHARS")),
    ("net.h", "GetAddrInfoExW(node, digits, %, NULL,", 1, ("NS_ALL",)),
    ("net.h", "if (rc == %) {", 1, ("WSA_IO_PENDING",)),
    ("net.h", "ioctlsocket(fd, (long)%,", 1, ("(DWORD)FIONBIO",)),
    ("net.h", "hints.flags = listener ? % : 0;", 1, ("AI_PASSIVE",)),
    ("net.h", "hints.type = %;", 1, ("SOCK_STREAM",)),
    ("net.h", "hints.protocol = %;", 1, ("IPPROTO_TCP",)),
    ("net.h", "addr->family != % && addr->family != %)", 1, ("AF_INET", "AF_INET6")),
    ("net.h", "uint64_t address[%];", 1, ("sizeof(SOCKADDR_STORAGE) / sizeof(ULONGLONG)",)),
    ("net.h", "bytes[%] * 256 + bytes[%]", 1, ("__builtin_offsetof(SOCKADDR_IN, sin_port)",
                                                "__builtin_offsetof(SOCKADDR_IN, sin_port) + 1")),
    ("net.h", "bytes[%] * 256 + bytes[%]", 1, ("__builtin_offsetof(SOCKADDR_IN6, sin6_port)",
                                                "__builtin_offsetof(SOCKADDR_IN6, sin6_port) + 1")),
)


def observations(sources):
    for local, sdk, *_ in SCALARS + RECORDS:
        yield f"sizeof({local})", f"sizeof({sdk})"
        yield f"_Alignof({local})", f"_Alignof({sdk})"
    for local, sdk, fields in RECORDS:
        for left, right in fields:
            yield f"__builtin_offsetof({local}, {left})", f"__builtin_offsetof({sdk}, {right})"
            yield f"sizeof((({local} *)0)->{left})", f"sizeof((({sdk} *)0)->{right})"
    # A uint64_t supplies the storage for GetSystemTimeAsFileTime.
    yield "sizeof(uint64_t)", "sizeof(FILETIME)"
    yield "UINT32_MAX", "INFINITE"
    yield "UINT32_MAX", "TLS_OUT_OF_INDEXES"
    yield "WS_WOULD_BLOCK", "WSAEWOULDBLOCK"
    yield "WS_SOL_SOCKET", "SOL_SOCKET"
    yield "WS_EXCLUSIVEADDRUSE", "SO_EXCLUSIVEADDRUSE"
    yield "WS_ERROR", "SO_ERROR"
    yield "WS_IPPROTO_TCP", "IPPROTO_TCP"
    yield "WS_TCP_NODELAY", "TCP_NODELAY"
    compact = {name: re.sub(r"/\*.*?\*/|//[^\n]*|\s+", "", source, flags=re.S)
               for name, source in sources.items()}
    for name, context, count, expected in LITERALS:
        pattern = re.escape(context.replace(" ", "")).replace("%", r"(0x[\da-fA-F]+[uUlL]*|\d+)")
        matches = list(re.finditer(pattern, compact[name]))
        if len(matches) != count:
            raise ValueError(f"expected {count} occurrences of {context!r} in {name}")
        for match in matches:
            yield from zip(match.groups(), expected, strict=True)


def imports(directory, sources):
    names = []
    for stem in ("services", "ntdll", "advapi32", "bcrypt", "shell32", "ws2_32"):
        tokens = (directory / f"{stem}.def").read_text(encoding="ascii").split()
        if (len(tokens) < 4 or tokens[0] != "LIBRARY" or tokens[2] != "EXPORTS"
                or any(not re.fullmatch(r"\w+", name) for name in tokens[3:])):
            raise ValueError(f"unexpected format of {stem}.def")
        names.extend(tokens[3:])
    if len(set(names)) != len(names):
        raise ValueError("duplicate services import")
    declarations = [name for source in sources.values()
                    for name in re.findall(r"^WIN\s+[^\n(]*?\b(\w+)\(", source, re.M)]
    if sorted(declarations) != sorted(names):
        raise ValueError("service declarations and import lists differ")
    return names


def probe(clang, arch, directory, expressions, functions):
    args = [clang, "--no-default-config", f"--target={arch}-pc-windows-msvc",
            "-std=c11", "-x", "c", "-", "-S", "-emit-llvm", "-o", "-"]
    source = SDK
    if directory is not None:
        source = "#include <services.c>\n"
        args += ["-ffreestanding", "-nostdinc", "-I", directory / "include",
                 "-I", directory, "-I", directory.parents[1]]
    source += "".join(f"const unsigned long long mk_abi_{i} = (unsigned long long)({expr});\n"
                      for i, expr in enumerate(expressions))
    # Taking the addresses requires declarations even for otherwise unused imports.
    source += "void *mk_abi_imports[] = {" + ",".join(f"(void *)&{name}" for name in functions) + "};\n"
    env = {k: v for k, v in os.environ.items() if k.upper() not in {"CPATH", "C_INCLUDE_PATH", "INCLUDE"}}
    result = subprocess.run(args, input=source.encode("ascii"), stdout=subprocess.PIPE, env=env, check=True)
    return result.stdout.decode("utf-8").replace("\r\n", "\n")


def decode(ir, arch, count, functions):
    if not re.search(rf'^target triple = "{arch}-pc-windows-msvc[\d.]*"$', ir, re.M):
        raise ValueError(f"expected {arch} Windows MSVC target")
    values = re.findall(r"^@mk_abi_(\d+) = [^\n]*constant i64 (-?\d+),", ir, re.M)
    if sorted(int(i) for i, _ in values) != list(range(count)):
        raise ValueError("missing or malformed ABI observation")
    by_index = {int(i): int(number) for i, number in values}
    signatures = {}
    for result, name, args in re.findall(r"^declare ([^@\n]+)@(\w+)\(([^()\n]*)\)", ir, re.M):
        if name in functions:
            # Linkage (notably BCryptGenRandom) and noundef do not affect
            # register widths or argument order. Keep the calling convention.
            result = re.sub(r"^(dllimport|dso_local) ", "", result)
            signatures[name] = f"{result.strip()}({args})".replace(" noundef", "")
    missing = set(functions) - signatures.keys()
    if missing:
        raise ValueError(f"missing declarations for {sorted(missing)}")
    return [by_index[i] for i in range(count)] + [signatures[name] for name in functions]


def audit(clang, arch, directory=WINDOWS):
    sources = {name: (directory / name).read_text(encoding="utf-8")
               for name in ("services.c", "fs.h", "net.h", "scheduler.h")}
    functions = imports(directory, sources)
    local, sdk = zip(*observations(sources))
    left = decode(probe(clang, arch, directory, local, functions), arch, len(local), functions)
    right = decode(probe(clang, arch, None, sdk, functions), arch, len(sdk), functions)
    differences = [f"{label}: services {a}, SDK {b}" for label, a, b in
                   zip((*sdk, *functions), left, right, strict=True) if a != b]
    if differences:
        raise ValueError("\n".join(differences))
    print(f"{arch} Windows SDK matches {len(functions)} import signatures and {len(local)} ABI observations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--architecture", choices=("x86_64", "aarch64"), required=True)
    parser.add_argument("--clang", type=Path, default=Path("C:/Program Files/LLVM/bin/clang.exe"))
    options = parser.parse_args()
    try:
        audit(options.clang, options.architecture)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Windows SDK ABI check failed: {error}\n")
