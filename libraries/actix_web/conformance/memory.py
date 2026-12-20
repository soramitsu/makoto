# Memory diagnostic (macOS): drive soak.py's request mix at the demo server
# (Core mode, loopback) over 16 persistent connections in phases, and print
# `vmmap -summary` of the server between phases: the default malloc zone's
# live allocation count and bytes (constant = no leak) against its resident
# size and fragmentation.
#   python3.12 -I conformance/memory.py conformance/demo/target/debug/actix_web_demo 100000,400000,500000
import subprocess, sys, threading, time
src = open('conformance/soak.py').read().split('def main():')[0]
BIN = sys.argv[1]; PHASES = [int(x) for x in sys.argv[2].split(',')]
ns = {'__name__': 'soak', 'sys': sys}
sys.argv = ['soak', BIN, '0', '16', '100000000']
exec(compile(src, 'soak.py', 'exec'), ns)
proc = subprocess.Popen([BIN, 'c', '0', '1024'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
port = int(proc.stdout.readline().decode().split()[1])
conns = [ns['Conn'](port) for _ in range(16)]
base = [0]
def w(i, n):
    c = conns[i]
    for j in range(n // 16):
        k = base[0] + i * n + j
        raw, want, body = ns['plan'](k)
        c.s.sendall(raw); st, got = c.response()
        if st != want or c.closing:
            print('unexpected', st); c.s.close(); conns[i] = c = ns['Conn'](port)
def snap(label):
    vm = subprocess.run(['/usr/bin/vmmap', '-summary', str(proc.pid)], capture_output=True, text=True).stdout
    rss = subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(proc.pid)], capture_output=True, text=True).stdout.strip()
    keep = [l for l in vm.splitlines() if l.startswith(('Physical footprint', 'MALLOC_', 'Stack', 'VM_ALLOCATE', 'TOTAL', 'DefaultMallocZone'))]
    print('==', label, 'rss', rss); print('\n'.join(keep))
done = 0
snap('start')
for n in PHASES:
    ts = [threading.Thread(target=w, args=(i, n)) for i in range(16)]
    [t.start() for t in ts]; [t.join() for t in ts]
    base[0] += 16 * n; done += n
    snap('after %d requests' % done)
for c in conns: c.s.close()
time.sleep(1); snap('connections closed')
c = ns['Conn'](port); c.s.sendall(b'POST /__demo/stop HTTP/1.1\r\nHost: t\r\nContent-Length: 0\r\n\r\n'); c.response(); c.s.close()
proc.communicate(timeout=60)
