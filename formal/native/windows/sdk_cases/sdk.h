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
