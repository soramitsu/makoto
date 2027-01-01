// Compare the types that posix.h and host_windows.h declare for the Windows
// API with those of its own headers. Compiling this file is the test.
#define MAKOTO_WINDOWS_CALLS
#define MAKOTO_WINDOWS_LAYOUT
#include <windows.h>
#include <winternl.h>
#include "posix.h"
#include "../host_windows.h"

#define SIZE(a, b) _Static_assert(sizeof(a) == sizeof(b), #a)
#define PLACE(a, x, b, y) _Static_assert(offsetof(a, x) == offsetof(b, y) && sizeof(((a *)0)->x) == sizeof(((b *)0)->y), #a "." #x)

SIZE(win_char, WCHAR);
SIZE(win_dword, DWORD);
SIZE(win_long, NTSTATUS);
SIZE(win_info, BY_HANDLE_FILE_INFORMATION);
PLACE(win_info, attributes, BY_HANDLE_FILE_INFORMATION, dwFileAttributes);
PLACE(win_info, volume, BY_HANDLE_FILE_INFORMATION, dwVolumeSerialNumber);
PLACE(win_info, size_hi, BY_HANDLE_FILE_INFORMATION, nFileSizeHigh);
PLACE(win_info, size_lo, BY_HANDLE_FILE_INFORMATION, nFileSizeLow);
PLACE(win_info, links, BY_HANDLE_FILE_INFORMATION, nNumberOfLinks);
PLACE(win_info, index_hi, BY_HANDLE_FILE_INFORMATION, nFileIndexHigh);
PLACE(win_info, index_lo, BY_HANDLE_FILE_INFORMATION, nFileIndexLow);
SIZE(win_io, IO_STATUS_BLOCK);
// The flags share their place with this byte. The headers declare them only for
// newer versions of Windows (_WIN32_WINNT).
_Static_assert(offsetof(win_target, flags) == offsetof(FILE_RENAME_INFO, ReplaceIfExists), "win_target.flags");
PLACE(win_target, root, FILE_RENAME_INFO, RootDirectory);
PLACE(win_target, bytes, FILE_RENAME_INFO, FileNameLength);
_Static_assert(offsetof(win_target, name) == offsetof(FILE_RENAME_INFO, FileName), "win_target.name");
SIZE(win_security, SECURITY_ATTRIBUTES);
PLACE(win_security, inherit, SECURITY_ATTRIBUTES, bInheritHandle);
SIZE(win_process, PROCESS_INFORMATION);
PLACE(win_process, pid, PROCESS_INFORMATION, dwProcessId);
SIZE(win_startup, STARTUPINFOEXW);
PLACE(win_startup, flags, STARTUPINFOEXW, StartupInfo.dwFlags);
PLACE(win_startup, input, STARTUPINFOEXW, StartupInfo.hStdInput);
PLACE(win_startup, output, STARTUPINFOEXW, StartupInfo.hStdOutput);
PLACE(win_startup, errors, STARTUPINFOEXW, StartupInfo.hStdError);
PLACE(win_startup, attributes, STARTUPINFOEXW, lpAttributeList);
SIZE(win_system, SYSTEM_INFO);
PLACE(win_system, processors, SYSTEM_INFO, dwNumberOfProcessors);
SIZE(win_version, OSVERSIONINFOW);
PLACE(win_version, build, OSVERSIONINFOW, dwBuildNumber);

// The numbers that stand in the calls.
_Static_assert(PROC_THREAD_ATTRIBUTE_HANDLE_LIST == 0x20002, "handle list");
_Static_assert((EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT) == 0x80400, "process flags");
_Static_assert(STARTF_USESTDHANDLES == 0x100, "startup flags");
_Static_assert((FILE_FLAG_OPEN_REPARSE_POINT | FILE_ATTRIBUTE_NORMAL) == 0x200080, "file flags");
_Static_assert((FORMAT_MESSAGE_FROM_SYSTEM | FORMAT_MESSAGE_IGNORE_INSERTS) == 0x1200, "message flags");
_Static_assert((FILE_LIST_DIRECTORY | FILE_TRAVERSE) == 0x21 && (DELETE | SYNCHRONIZE | FILE_READ_ATTRIBUTES) == 0x110080, "access rights");
_Static_assert(WC_ERR_INVALID_CHARS == 0x80 && CP_UTF8 == 65001 && WAIT_TIMEOUT == 258, "text and waits");
_Static_assert(ERROR_HANDLE_EOF == 38 && ERROR_LOCK_VIOLATION == 33 && ERROR_SHARING_VIOLATION == 32, "errors");
