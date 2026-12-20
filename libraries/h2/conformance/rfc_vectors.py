"""Known answers from RFC 7541 Appendix C.

Each sequence is decoded with one decoder state, in order. `table` is the dynamic table
after the block, newest entry first, and `size` its size in octets.
"""

DATE1 = b"Mon, 21 Oct 2013 20:13:21 GMT"
DATE2 = b"Mon, 21 Oct 2013 20:13:22 GMT"
LOC = b"https://www.example.com"
COOKIE = b"foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"

REQ1 = [(b":method", b"GET"), (b":scheme", b"http"), (b":path", b"/"),
        (b":authority", b"www.example.com")]
REQ2 = REQ1 + [(b"cache-control", b"no-cache")]
REQ3 = [(b":method", b"GET"), (b":scheme", b"https"), (b":path", b"/index.html"),
        (b":authority", b"www.example.com"), (b"custom-key", b"custom-value")]
RES1 = [(b":status", b"302"), (b"cache-control", b"private"), (b"date", DATE1),
        (b"location", LOC)]
RES2 = [(b":status", b"307"), (b"cache-control", b"private"), (b"date", DATE1),
        (b"location", LOC)]
RES3 = [(b":status", b"200"), (b"cache-control", b"private"), (b"date", DATE2),
        (b"location", LOC), (b"content-encoding", b"gzip"), (b"set-cookie", COOKIE)]

T_REQ1 = [(b":authority", b"www.example.com")]
T_REQ2 = [(b"cache-control", b"no-cache")] + T_REQ1
T_REQ3 = [(b"custom-key", b"custom-value")] + T_REQ2
T_RES1 = [(b"location", LOC), (b"date", DATE1), (b"cache-control", b"private"),
          (b":status", b"302")]
T_RES2 = [(b":status", b"307"), (b"location", LOC), (b"date", DATE1),
          (b"cache-control", b"private")]
T_RES3 = [(b"set-cookie", COOKIE), (b"content-encoding", b"gzip"), (b"date", DATE2)]


def h(s):
    return bytes.fromhex(s.replace(" ", "").replace("\n", ""))


# (name, decoder table limit, [(block, fields, table, size)])
SEQUENCES = [
    ("C.2.1", 4096, [(h("400a 6375 7374 6f6d 2d6b 6579 0d63 7573 746f 6d2d 6865 6164 6572"),
                      [(b"custom-key", b"custom-header")],
                      [(b"custom-key", b"custom-header")], 55)]),
    ("C.2.2", 4096, [(h("040c 2f73 616d 706c 652f 7061 7468"),
                      [(b":path", b"/sample/path")], [], 0)]),
    ("C.2.3", 4096, [(h("1008 7061 7373 776f 7264 0673 6563 7265 74"),
                      [(b"password", b"secret")], [], 0)]),
    ("C.2.4", 4096, [(h("82"), [(b":method", b"GET")], [], 0)]),
    ("C.3", 4096, [
        (h("8286 8441 0f77 7777 2e65 7861 6d70 6c65 2e63 6f6d"), REQ1, T_REQ1, 57),
        (h("8286 84be 5808 6e6f 2d63 6163 6865"), REQ2, T_REQ2, 110),
        (h("8287 85bf 400a 6375 7374 6f6d 2d6b 6579 0c63 7573 746f 6d2d 7661 6c75 65"),
         REQ3, T_REQ3, 164),
    ]),
    ("C.4", 4096, [
        (h("8286 8441 8cf1 e3c2 e5f2 3a6b a0ab 90f4 ff"), REQ1, T_REQ1, 57),
        (h("8286 84be 5886 a8eb 1064 9cbf"), REQ2, T_REQ2, 110),
        (h("8287 85bf 4088 25a8 49e9 5ba9 7d7f 8925 a849 e95b b8e8 b4bf"), REQ3, T_REQ3, 164),
    ]),
    ("C.5", 256, [
        (h("4803 3330 3258 0770 7269 7661 7465 611d 4d6f 6e2c 2032 3120 4f63 7420 3230 3133"
           " 2032 303a 3133 3a32 3120 474d 546e 1768 7474 7073 3a2f 2f77 7777 2e65 7861 6d70"
           " 6c65 2e63 6f6d"), RES1, T_RES1, 222),
        (h("4803 3330 37c1 c0bf"), RES2, T_RES2, 222),
        (h("88c1 611d 4d6f 6e2c 2032 3120 4f63 7420 3230 3133 2032 303a 3133 3a32 3220 474d"
           " 54c0 5a04 677a 6970 7738 666f 6f3d 4153 444a 4b48 514b 425a 584f 5157 454f 5049"
           " 5541 5851 5745 4f49 553b 206d 6178 2d61 6765 3d33 3630 303b 2076 6572 7369 6f6e"
           " 3d31"), RES3, T_RES3, 215),
    ]),
    ("C.6", 256, [
        (h("4882 6402 5885 aec3 771a 4b61 96d0 7abe 9410 54d4 44a8 2005 9504 0b81 66e0 82a6"
           " 2d1b ff6e 919d 29ad 1718 63c7 8f0b 97c8 e9ae 82ae 43d3"), RES1, T_RES1, 222),
        (h("4883 640e ffc1 c0bf"), RES2, T_RES2, 222),
        (h("88c1 6196 d07a be94 1054 d444 a820 0595 040b 8166 e084 a62d 1bff c05a 839b d9ab"
           " 77ad 94e7 821d d7f2 e6c7 b335 dfdf cd5b 3960 d5af 2708 7f36 72c1 ab27 0fb5 291f"
           " 9587 3160 65c0 03ed 4ee5 b106 3d50 07"), RES3, T_RES3, 215),
    ]),
]
