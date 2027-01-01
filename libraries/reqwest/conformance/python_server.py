#!/usr/bin/env python3
"""Two servers from Python's standard library, over TLS 1.3 on 127.0.0.1.

usage: python_server.py CERT KEY DIRECTORY

They are peers that share no code with Makoto. The first is an HTTP/1.1
handler that keeps connections open and echoes a POST. The second serves the
files of DIRECTORY with SimpleHTTPRequestHandler, which speaks HTTP/1.0. The
first line of the output is `ports A B`.
"""
import http.server
import ssl
import sys
import threading


class Echo(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def do_GET(self):
        body = b"hello from http.server\n"
        self.send_response(200)
        self.send_header("content-type", "text/plain")
        self.send_header("content-length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        data = self.rfile.read(int(self.headers.get("content-length", "0")))
        self.send_response(201)
        self.send_header("content-length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *args):
        pass


class Files(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=sys.argv[3], **kwargs)

    def log_message(self, *args):
        pass


context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
context.minimum_version = ssl.TLSVersion.TLSv1_3
context.load_cert_chain(sys.argv[1], sys.argv[2])
servers = []
for handler in (Echo, Files):
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
    server.socket = context.wrap_socket(server.socket, server_side=True)
    threading.Thread(target=server.serve_forever).start()
    servers.append(server)
print("ports", *(server.server_address[1] for server in servers), flush=True)
