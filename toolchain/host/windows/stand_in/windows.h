// The part of the Windows API that posix.c uses, for a test on another
// system. See stand_in.c.
#ifndef STAND_IN_WINDOWS_H
#define STAND_IN_WINDOWS_H
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#ifndef STAND_IN_ITSELF  // the C runtime of Windows has another number
#undef EAGAIN
#define EAGAIN 11
#endif
#define WINAPI
#define NTAPI
#define __stdcall
typedef uint32_t DWORD, ULONG, UINT;
typedef int32_t LONG, NTSTATUS;
typedef int BOOL;
typedef uint16_t USHORT;
typedef uint8_t BOOLEAN, UCHAR;
typedef void *HANDLE, *PVOID;
typedef const void *LPCVOID;
typedef int FILE_INFORMATION_CLASS;
typedef union { struct { DWORD LowPart; LONG HighPart; }; int64_t QuadPart; } LARGE_INTEGER;
typedef struct { DWORD dwLowDateTime, dwHighDateTime; } FILETIME;
typedef struct {
    DWORD dwFileAttributes;
    FILETIME ftCreationTime, ftLastAccessTime, ftLastWriteTime;
    DWORD dwVolumeSerialNumber, nFileSizeHigh, nFileSizeLow, nNumberOfLinks, nFileIndexHigh, nFileIndexLow;
} BY_HANDLE_FILE_INFORMATION;
typedef struct { LARGE_INTEGER CreationTime, LastAccessTime, LastWriteTime, ChangeTime; DWORD FileAttributes; } FILE_BASIC_INFO;
typedef struct { DWORD NextEntryOffset, StreamNameLength; LARGE_INTEGER StreamSize, StreamAllocationSize; wchar_t StreamName[1]; } FILE_STREAM_INFO;
typedef struct {
    DWORD NextEntryOffset, FileIndex;
    LARGE_INTEGER CreationTime, LastAccessTime, LastWriteTime, ChangeTime, EndOfFile, AllocationSize;
    DWORD FileAttributes, FileNameLength, EaSize;
    wchar_t FileName[1];
} FILE_FULL_DIR_INFO;
enum { FileBasicInfo = 0, FileStreamInfo = 7, FileFullDirectoryInfo = 14 };
typedef struct { uintptr_t Internal, InternalHigh; DWORD Offset, OffsetHigh; HANDLE hEvent; } OVERLAPPED;
typedef struct { USHORT Length, MaximumLength; wchar_t *Buffer; } UNICODE_STRING;
typedef struct { ULONG Length; HANDLE RootDirectory; UNICODE_STRING *ObjectName; ULONG Attributes; void *SecurityDescriptor, *Quality; } OBJECT_ATTRIBUTES;
typedef struct { void *Pointer; uintptr_t Information; } IO_STATUS_BLOCK, *PIO_STATUS_BLOCK;
#define InitializeObjectAttributes(o, name, flags, root, security) \
    (*(o) = (OBJECT_ATTRIBUTES){sizeof(OBJECT_ATTRIBUTES), root, name, flags, security, NULL})
#define INVALID_HANDLE_VALUE ((HANDLE)(intptr_t)-1)
#define INVALID_FILE_ATTRIBUTES UINT32_MAX
#define INFINITE UINT32_MAX
#define MAX_PATH 260
#define CP_UTF8 65001
#define MB_ERR_INVALID_CHARS 8
#define WC_ERR_INVALID_CHARS 0x80
#define DELETE 0x10000u
#define SYNCHRONIZE 0x100000u
#define GENERIC_READ 0x80000000u
#define GENERIC_WRITE 0x40000000u
#define FILE_READ_ATTRIBUTES 0x80u
#define FILE_LIST_DIRECTORY 1u
#define FILE_TRAVERSE 0x20u
#define FILE_GENERIC_READ 0x120089u
#define FILE_ATTRIBUTE_NORMAL 0x80
#define FILE_ATTRIBUTE_DIRECTORY 0x10
#define FILE_ATTRIBUTE_TEMPORARY 0x100
#define FILE_ATTRIBUTE_REPARSE_POINT 0x400
#define FILE_FLAG_BACKUP_SEMANTICS 0x2000000u
#define FILE_FLAG_DELETE_ON_CLOSE 0x4000000u
#define FILE_FLAG_OPEN_REPARSE_POINT 0x200000u
#define FILE_TYPE_DISK 1
#define FILE_BEGIN 0
#define FILE_CURRENT 1
#define OBJ_CASE_INSENSITIVE 0x40
#define LOCKFILE_FAIL_IMMEDIATELY 1
#define LOCKFILE_EXCLUSIVE_LOCK 2
#define STACK_SIZE_PARAM_IS_A_RESERVATION 0x10000
#define BCRYPT_USE_SYSTEM_PREFERRED_RNG 2
typedef struct { void *dacl; BOOL present; } SECURITY_DESCRIPTOR;
typedef struct { DWORD nLength; void *lpSecurityDescriptor; BOOL bInheritHandle; } SECURITY_ATTRIBUTES;
#define SECURITY_DESCRIPTOR_REVISION 1
BOOL InitializeSecurityDescriptor(SECURITY_DESCRIPTOR *, DWORD);
BOOL SetSecurityDescriptorDacl(SECURITY_DESCRIPTOR *, BOOL, void *, BOOL);
HANDLE CreateEventW(SECURITY_ATTRIBUTES *, BOOL, BOOL, const wchar_t *);
HANDLE OpenEventW(DWORD, BOOL, const wchar_t *);
enum { CREATE_NEW = 1, CREATE_ALWAYS, OPEN_EXISTING, OPEN_ALWAYS };
enum {
    ERROR_FILE_NOT_FOUND = 2, ERROR_ACCESS_DENIED = 5, ERROR_NO_MORE_FILES = 18, ERROR_LOCK_VIOLATION = 33,
    ERROR_HANDLE_EOF = 38, ERROR_BROKEN_PIPE = 109, ERROR_ALREADY_EXISTS = 183, ERROR_IO_PENDING = 997
};
DWORD GetLastError(void);
void SetLastError(DWORD);
BOOL CloseHandle(HANDLE);
HANDLE CreateFileW(const wchar_t *, DWORD, DWORD, void *, DWORD, DWORD, HANDLE);
HANDLE ReOpenFile(HANDLE, DWORD, DWORD, DWORD);
BOOL CreateDirectoryW(const wchar_t *, void *);
BOOL CreateHardLinkW(const wchar_t *, const wchar_t *, void *);
DWORD GetFileAttributesW(const wchar_t *);
BOOL GetFileInformationByHandle(HANDLE, BY_HANDLE_FILE_INFORMATION *);
BOOL GetFileInformationByHandleEx(HANDLE, int, void *, DWORD);
DWORD GetFileType(HANDLE);
DWORD GetFinalPathNameByHandleW(HANDLE, wchar_t *, DWORD, DWORD);
DWORD GetFullPathNameW(const wchar_t *, DWORD, wchar_t *, wchar_t **);
DWORD GetTempPathW(DWORD, wchar_t *);
BOOL SetFilePointerEx(HANDLE, LARGE_INTEGER, LARGE_INTEGER *, DWORD);
BOOL ReadFile(HANDLE, void *, DWORD, DWORD *, OVERLAPPED *);
BOOL WriteFile(HANDLE, const void *, DWORD, DWORD *, OVERLAPPED *);
BOOL FlushFileBuffers(HANDLE);
BOOL LockFileEx(HANDLE, DWORD, DWORD, DWORD, DWORD, OVERLAPPED *);
BOOL UnlockFileEx(HANDLE, DWORD, DWORD, DWORD, OVERLAPPED *);
int MultiByteToWideChar(UINT, DWORD, const char *, int, wchar_t *, int);
int WideCharToMultiByte(UINT, DWORD, const wchar_t *, int, char *, int, const char *, BOOL *);
wchar_t *GetEnvironmentStringsW(void);
BOOL FreeEnvironmentStringsW(wchar_t *);
BOOL GetConsoleMode(HANDLE, DWORD *);
UINT GetConsoleOutputCP(void);
BOOL SetConsoleOutputCP(UINT);
DWORD WaitForSingleObject(HANDLE, DWORD);
BOOL GetExitCodeThread(HANDLE, DWORD *);
wchar_t *GetCommandLineW(void);
wchar_t **CommandLineToArgvW(const wchar_t *, int *);
HANDLE LocalFree(HANDLE);
void Sleep(DWORD);
void GetSystemTimePreciseAsFileTime(FILETIME *);
BOOL QueryPerformanceCounter(LARGE_INTEGER *);
BOOL QueryPerformanceFrequency(LARGE_INTEGER *);
NTSTATUS NtCreateFile(HANDLE *, DWORD, OBJECT_ATTRIBUTES *, IO_STATUS_BLOCK *, LARGE_INTEGER *, ULONG, ULONG, ULONG, ULONG, void *, ULONG);
ULONG RtlNtStatusToDosError(NTSTATUS);
NTSTATUS BCryptGenRandom(void *, UCHAR *, ULONG, ULONG);
int _open_osfhandle(intptr_t, int);
intptr_t _get_osfhandle(int);
int _close(int);
int _setmode(int, int);
uintptr_t _beginthreadex(void *, unsigned, unsigned (*)(void *), void *, unsigned, unsigned *);
size_t stand_in_length(const wchar_t *);
#define wcslen stand_in_length
#endif
