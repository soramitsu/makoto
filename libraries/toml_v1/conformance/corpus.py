"""The documents the harness runs: written here, none downloaded. The shape of
the cases follows the TOML test suite (one feature per document, valid and
invalid); every value also goes through three contexts, two rich documents are
cut at every byte and changed at every byte, and a seeded generator adds more.
"""

import random
import subprocess
from pathlib import Path

NIUE = Path("/Users/takemiyamakoto/soramitsudev/niue-payments")
IROHA = Path("/Users/takemiyamakoto/soramitsudev/iroha")
IROHA_REVISION = "8ad73c5c"

VALUES = r'''
1|-7|+3|0|-0|+0|1_000|1_2_3|0x1F|0xdead_BEEF|0o17|0b1101|0x7FFFFFFFFFFFFFFF
9223372036854775807|-9223372036854775808|9223372036854775808|-9223372036854775809
18446744073709551616|0x8000000000000000|0xFFFFFFFFFFFFFFFFFF|0o1000000000000000000000
0b1000000000000000000000000000000000000000000000000000000000000000|99999999999999999999999
01|-01|+01|00|0_1|1_|_1|1__0|1_a|+_1|0x|0xG|0x_1|0x1_|0x1__2|0X1|0O7|0B1|0o8|0b2|+0x1|-0o7|0x1.5|1a|+|-|++1|+-1
1.5|-0.0|+1.0|3.14_15|1_0.2_5|6.02e23|1E5|1e+5|1e-5|1e0_1|5e-324|1.7976931348623157e308|1.7976931348623158e308
1.7976931348623159e308|1.797693134862315807e308|1.797693134862315808e308|179769313486231580793e288
0.0000001797693134862316e315|1e308|1e309|-1e309|1e400|-1e400|1e-400|0e999|0.0e99999999999|1e99999999999|-1e99999999999|1e-99999999999
.5|5.|5.e1|1.|1._5|1_.5|1.5_|1.5__1|1e|1e+|1e_1|1e1_|1e1__1|1.e5|1.2.3|1e5.5|00.5|01.5|-.5|+.5|1.5.|1.5e+_1|1e5e5
inf|+inf|-inf|nan|+nan|-nan|Inf|NaN|infinity|in|na|nano|++inf|+in
true|false|True|FALSE|tru|truee|fals|t|f|nil|null
1979-05-27|1979-05-27T07:32:00|1979-05-27t07:32:00z|1979-05-27 07:32:00Z|1979-05-27T07:32:00.5|1979-05-27T07:32:00.123456789123
1979-05-27T07:32:00+09:00|1979-05-27T07:32:00-07:00|1979-05-27T07:32:00.999-23:59|1979-05-27T00:00:00-00:00|0000-01-01|9999-12-31
1979-05-27T07:32|1979-05-27T07:32Z|1979-05-27 07:32|1979-05-27T07|1979-05-27T|1979-05-27 |1979-05-27  07:32:00|1979-05-27T24:00:00|1979-05-27T07:60:00
1979-05-27T07:32:61|1979-05-27T07:32:60|1979-05-27T07:32:00.|1979-05-27T07:32:00+24:00|1979-05-27T07:32:00+09:60|1979-05-27T07:32:00+09|1979-05-27T07:32:00+0900
1979-13-01|1979-00-01|1979-01-00|1979-01-32|1979-04-31|1979-02-29|2000-02-29|1900-02-29|2004-02-30|1979-5-27|1979-05-7|979-05-27|19790-05-27|1979-05|1979-|1979-05-|1979/05/27|1979-05-27x
07:32:00|07:32:00.5|07:32:00.000|07:32|07:3|07:|07:32:|07:32:0|07:32:60|07:32:61|24:00:00|07:60:00|7:32:00|07:32:00Z|07:32:00.|0732|07:32.5|23:59:59.999999999
|x|"|'|]|}|=|,|#|\|é|[|{|[1|{a=1|@
[]|[ ]|[1]|[1,]|[1, 2]|[1,2,]|[,]|[1,,2]|[1 2]|[1,2|[[1],["a"]]|[1,"a",true,1.5,1979-05-27]|[x]|[1,x]|[ 1 , 2 ]|[1]]|[=]|[1=2]
{}|{ }|{a=1}|{a=1,b=2}|{ a = 1 , b = 2 }|{a=1,}|{,}|{a=1,,b=2}|{a}|{a=}|{a=1 b=2}|{a=1|{=1}|{a.b=1,a.c=2}|{a.b=1,a=2}|{a=1,a.b=2}|{a={},a.b=1}|{a=1,a=2}|{a=1,"a"=2}
{a=1,a=2,b=x}|{a=1,a=2,}|{a=1,a=2 b}|{a=[],a.b=1}|{a.b.c=1,a.b.d=2}|{a.b=1,a.b.c=2}|{"a"."b"=1}|{a.=1}|{.a=1}|{a..b=1}|{a=1]|{a=1}}|{1=1}|{a = [1,2], b = {c = "d"}}
'''.strip("\n")

STRINGS = [
    r'""', r'"a"', r'"a b # c"', r'"\b\t\n\f\r\"\\"', r'"\u00e9\U0001F600"', r'"\u00E9"', r'"é日本😀"',
    r'"\e"', r'"\x41"', r'"\x4"', r'"\a"', r'"\é"', r'"\ "', r'"\/"', r'"\u12"', r'"\uD800"', r'"\uDFFF"', r'"\uE000"',
    r'"\U00110000"', r'"\U0010FFFF"', r'"\UFFFFFFFF"', r'"\U0001F6"', r'"\u00g0"', r'"\u', '"\\', '"a\\"', '"a', '"a\nb"', '"a\r\nb"',
    '"a\tb"', '"a\x00b"', '"a\x01"', '"a\x1f"', '"a\x7f"', '"a\x80"', '"\u2028"', r'"a"b', r'"a""b"', r'"" ""',
    "''", "'a'", r"'a\nb\'", "'a\"b'", "'a\tb'", "'a\x01'", "'a\x7f'", "'a", "'a\nb'", "'é'", "'a'b'", "'it''s'",
    '""""""', '"""a"""', '"""\na"""', '"""\r\na"""', '"""\r\r\na"""', '"""\ra"""', '"""a\nb"""', '"""a\r\nb"""', '"""a\rb"""',
    '"""a"b"""', '"""a""b"""', '"""a""""', '"""a"""""', '"""a""""""', '"""a"""""""', '"""""a"""', '"""a', '"""a"', '"""a""', '"""',
    '"""\\\n  a"""', '"""a\\\n\n \t\n b"""', '"""a\\  \n b"""', '"""a\\  b"""', '"""a\\\r\n b"""', '"""a\\\r b"""', '"""a\\\n\r b"""',
    '"""a\\\n\\\n b"""', '"""a\\"""', '"""a\\\n"""', '"""a\\\n', '"""a\\', '"""a\\q"""', '"""\\e"""', '"""\\x41"""', '"""\\u00e9"""', '"""\\uD800"""',
    '"""a\x00"""', '"""a"\x00"""', '"""a""\x00"""', '"""a"\r"""', '"""a\x7f"""', '"""é\r\n日"""', '"""\\\r\na\r\n"""', '"""\\ \n\n"a"""',
    "''''''", "'''a'''", "'''\na'''", "'''\r\na'''", "'''\ra'''", "'''a\nb'''", "'''a\r\nb'''", "'''a\rb'''", "'''a'b'''", "'''a''b'''",
    "'''a''''", "'''a'''''", "'''a''''''", "'''a'''''''", "'''''a'''", "'''a", "'''a'", "'''a''", "'''", "'''a'\x00'''", "'''a''\x01'''",
    "'''a\x00'''", "'''a\\\n b'''", "'''a'\r'''", "'''é\r\n日'''", "'''a'\r\nb'''",
]

DOCUMENTS = [
    '', '\n', '\r\n', '\r', '\ra=1', ' ', '\t \n', '#', '# c', '# c\n', '# c\r\n', '# c\r', '# c\rb', '# \x00', '# \x7f\n', '# é', '#\x1f',
    '\ufeffa=1', '\ufeff', '\ufeff\ufeffa=1', 'a=1\ufeff', '\ufeff#x', ' \ufeffa=1',
    'a', 'a =', 'a = ', 'a 1', '= 1', 'a = 1 b = 2', 'a = 1 # c', 'a = 1# c', 'a = 1 #\x00', 'a = 1\r', 'a = 1\rb = 2', 'a = 1\r\nb = 2',
    'a == 1', 'a = = 1', 'a\n= 1', 'a =\n1', 'a = \n', 'a b = 1', 'a.b = 1', 'a . b = 1', 'a. b.\tc = 1', 'a. = 1', '.a = 1', 'a..b = 1', 'a.b. = 1',
    '"" = 1', "'' = 1", '"a b" = 1', "'a b' = 1", '"a.b" = 1', '"a\\nb" = 1', '"a\nb" = 1', '"a = 1', "'a = 1", '"\\q" = 1', '"\\u00e9" = 1\n"é" = 2',
    '"""a""" = 1', "'''a''' = 1", 'é = 1', 'aé = 1', 'a@b = 1', 'a+ = 1', '- = 1', '_ = 1', '1 = 1', '1.5 = 1', '1.5.6 = 1\n1.5.7 = 2', 'true = 1', 'a[0] = 1',
    'a=1\na=2', 'a=1\n"a"=2', "a=1\n'a'=2", '"a"=1\n"\\u0061"=2', 'a.b=1\na.b=2', 'a.b=1\na.c=2', 'a=1\na.b=2', 'a.b=1\na=2', 'a.b=1\na.b.c=2',
    'a={}\na.b=1', 'a=[]\na.b=1', 'a="s"\na.b=1', 'a=1.5\na.b=1', 'a=true\na.b=1', 'a=1979-05-27\na.b=1', 'a={b=1}\na.b.c=2', 'a.b=1\na.b=1\na.b=1',
    '"b c"=1\n"b c"=2', '"\\n"=1\n"\\n"=2', '""=1\n""=2', '"a\\tb"=1\n"a\\tb"=2', 'a."b.c".d=1\na."b.c"=2', 'é日=1', '"é"=1\n"é"=2',
    '[a]', '[a]\n', '[a]\nb=1', '[ a ]', '[ a . b ]', '[a.b]', '["a"]', "['a']", '["a.b".c]', '[a] # c', '[a]# c', '[a] b', '[a]b=1', '[a]\r', '[a]\r\nb=1',
    '[', '[]', '[ ]', '[a', '[a.', '[a.]', '[.a]', '[a..b]', '[a b]', '[a=b]', '[a]]', '[\na]', '[a\n]', '[a#]', '["a]', '["\\q"]', '[é]', '["""a"""]', '[1]', '[a.b',
    '[[a]]', '[[a]]\n', '[[ a ]]', '[[a.b]]', '[[a]', '[[a', '[[', '[[]]', '[[a]]b', '[[a] ]', '[ [a]]', '[[a]] # c', '[[a]] x', '[[a.]]', '[[a\n]]', '[[[a]]]', '[[a]]]',
    '[a]\n[a]', '[a]\nb=1\n[a]', '[a]\n["a"]', '[a.b]\n[a]', '[a.b]\n[a]\n[a]', '[a.b]\n[a.b]', '[a.b]\n[a.c]\n[a]\nd=1', '[a.b]\n[a]\nb=1', '[a]\nb=1\n[a.b]', '[a]\nb.c=1\n[a.b]', '[a]\nb.c=1\n[a.b.d]',
    'a=1\n[a]', 'a=1\n[a.b]', 'a={}\n[a]', 'a={}\n[a.b]', 'a={b={}}\n[a.b.c]', 'a=[]\n[a]', 'a=[]\n[[a]]', 'a=[{}]\n[[a]]', 'a=[{}]\n[a.b]', 'a.b=1\n[a]', 'a.b=1\n[a.c]', 'a.b=1\n[a.b]', 'a.b.c=1\n[a.b]',
    'a="s"\n[a.b.c]', 'a=1.5\n[a.b]', 'a=true\n[a.b]', 'a=07:32:00\n[a.b]',
    '[[a]]\n[[a]]', '[[a]]\nb=1\n[[a]]\nb=2', '[[a]]\nb=1\nb=2', '[[a]]\n[a]', '[a]\n[[a]]', '[[a]]\n[a.b]', '[[a]]\n[a.b]\n[a.b]', '[[a]]\n[a.b]\n[[a]]\n[a.b]', '[[a]]\n[[a.b]]\n[[a.b]]\n[a.b.c]', '[a.b]\n[[a]]',
    '[a.b]\n[[a.b]]', '[[a.b]]\n[a]\nc=1', '[[a.b]]\n[a]\nb=1', '[[a.b]]\n[a]\nb.c=1', '[[a.b]]\n[a]\nb.c.d=1', '[[a.b]]\n[a.b]', 'a.b=1\n[[a]]', 'a.b=1\n[[a.b]]', 'a.b=1\n[[a.c]]', '[[a]]\n[[a.a]]', '[a.b.c]\n[[a.b]]',
    '[a.b.c]\n[a]\nb.d=2', '[a.b.c]\n[a]\nb.x.y=1', '[a.b.c]\n[a]\nb.x.y=1\n[a.b]', '[a.b.c]\n[a]\nb.c.d=1', '[a.b.c]\n[a]\nb.c=1', '[a.b.c]\nz=9\n[a]\nb.c.z=1', '[a.b.c.d]\n[a]\nb.c.e=1', '[a.b.c.d]\n[a]\nb.x.y=1\n[a.b.c]\nq=1',
    '["b c"]\n["b c"]', "['b\"c']\n['b\"c']", "[\"b\\\"'c\"]\n[\"b\\\"'c\"]", '["\\n"]\n["\\n"]', '["\\u007f"]\n["\\u007f"]', '["\\u0001"]\n["\\u0001"]', '[""]\n[""]', '["a\\\\b"]\n["a\\\\b"]', '["\\t"]\n["\\t"]', '["é"]\n["é"]', '["\\b\\f\\r\\u0010"]\n["\\b\\f\\r\\u0010"]',
    '[x."b c"]\n[x."b c"]', '[x."b c".y]\na=1\na=2', '[ x . "b c" . y ]\na=1\na=2', '[x."b c".y]\na.q=1\na.q=2', '[[x."b c"]]\na=1\na=2', '[x]\n["x".y.z]\n[x."y".z]',
    'a = [\n1,\n2\n]', 'a = [ # c\n1, # d\n# e\n2 # f\n# g\n]', 'a = [ # c', 'a = [ # \x01\n]', 'a = [\r1]', 'a = [1 # c', 'a = [1\r]', 'a = [1, # c', 'a = [1, 2 # c', 'a = [1, 2\r]', 'a = [1,\r2]', 'a = [\n', 'a = [1,\n', 'a = [1\n',
    'a = [1, {b=1,b=2}]', 'a = [{b=1},{b=2}]', 'a = [{b=1\n}]', 'a = [{b=1 # c\n}]', 'a = [1, [2, x], 3]', 'a = [1, "b\\q"]', 'a = [1, 1979-13-01]', 'a = [0x]', 'a = [1.]', 'a = ["a" "b"]', 'a = ["é", é]',
    'a = {\n}', 'a = {\nb=1}', 'a = {b=1\n}', 'a = {b=1,\nc=2}', 'a = { # c\n}', 'a = {b # c\n=1}', 'a = {b=\n1}', 'a = {b=[\n1]}', 'a = {b=1,\n}', 'a = {b=1,,}', 'a = {b=1, # c\n c=2}', 'a = {b=1 # c', 'a = {b\n.c=1}', 'a = {\r}', 'a={b=1}\r',
    'a = {b=1,b=2}\nc', 'a = {b.c=1,b.c=2}', 'a = {b.c=1,b=2,c=x}', 'a = {b=1,b.c=2}', 'a = {b="s",b.c=2}', 'a = {b={c=1},b.d=2}', 'a = {b=[1],b.c.d=2}', 'a = {"b c"=1,"b c"=2}', 'a = {b."c d"=1,b."c d".e=2}', 'a={b.c.d=1,b.c=2}', 'a = {b."\\q"=1}', "a = {'b=1}",
    'a = {b = 1, c = {d = [1, {e = "f"}]}}', 'a = {b=07:32}', 'a = [07:32]', 'a = [1979-05-27 07:32:00, 1]', 'a = {b=1979-05-27 }', 'a = [1979-05-27 ]', 'a = 1979-05-27 # c', 'a = 1979-05-27 07:32:00 # c',
    'é日本 = 1', 'a = "é日本" x', 'a = é', '日 = 1\né', 'x = "日本" y = 1', '# 日本\nx = é', '日本', 'a = "日本\x00"', "a = '日本", '\n\n\n  é = 1', 'a=1\n\n\nb', 'a=1\nb\n', 'a=1\nb', 'x\u2028=1',
    'a = 1\x00', '\x00', '\x7f', '\x0b', '\x0c', 'a\x00=1', '\n\r', '\n\r\n', '\n \r', 'a=1\n\r', '!', '"', "'", '{', '}', ']', ',', '.', '=', '\\',
]

RICH = [
    '# é\n[a."b c"]\r\nx.y = [1, "z\\u00e9", {k = \'v\', l.m = 1.5e3}] # end\n[[t]]\nd = 1979-05-27T07:32:00.5-07:00\n[[t]]\ns = """\nq\\\n  w"e"""\nr = \'\'\'a\'b\'\'\'\nh = 0xF_f\nb = true\n',
    'chain = "00000000-0000-0000-0000-000000000000"\ntorii_url = "http://127.0.0.1:8080/"\n\n[basic_auth]\nweb_login = "u"\n\n[account]\ndomain = "niue.universal"\npublic_key = "ed0120AB"\nn = -12_3\n',
]


def deep(n, open_, close, inner="1"):
    return "a = " + open_ * n + inner + close * n


def git(where, *args):
    """A read-only git command in a checkout that others share."""
    return subprocess.run(["git", "--no-optional-locks", "-C", str(where), *args], check=True, stdout=subprocess.PIPE,
                          env={"PATH": "/usr/bin:/bin", "GIT_OPTIONAL_LOCKS": "0", "HOME": "/var/empty"}).stdout


def real_files():
    """Tracked TOML files only: the Niue repository tracks no client.toml (its
    hygiene check forbids it, they hold keys), so untracked files are not
    looked at. Iroha's sample client files come from the pinned revision."""
    for name in git(NIUE, "ls-files", "-z", "*.toml").decode().split("\0"):
        path = NIUE / name
        if name and path.is_file() and path.stat().st_size < 60000:
            yield "niue " + name, path.read_bytes()
    for name in ("configs/soranexus/taira/taira-canary-client.example.toml", "defaults/client.toml", "defaults/nexus/client.toml",
                 "demo/client-peer1.toml", "demo/clients/bob.toml", "demo/clients/no_pool.toml", "demo/clients/oracle.toml",
                 "demo/clients/yes_pool.toml"):
        yield "iroha " + name, git(IROHA, "show", IROHA_REVISION + ":" + name)


# The client.toml files Niue's own scripts write, with made-up values:
# deploy-public-test.py verifier_client, taira-ceremony.py (Kagami's base and
# its output), iroha_localnet.py, and the tables in client_config.rs's tests.
CLIENTS = [
    'chain = "00000000-0000-0000-0000-000000000000"\nnetwork_id = "n"\ntorii_url = "https://ledger.example/"\n\n'
    '[account]\nchain_discriminant = 369\npublic_key = "ed0120AB"\nprivate_key = "802620CD"\n',
    'chain = "c"\nnetwork_id = "n"\ntorii_url = "https://ledger.example/"\n[account]\nprofile = "taira"\nchain_discriminant = 369\n',
    'chain = "c"\ntorii_url = "http://127.0.0.1:8080/"\n\n[basic_auth]\nweb_login = "u"\npassword = "p"\n\n'
    '[account]\ndomain = "niue.universal"\npublic_key = "ed0120AB"\nprivate_key = "802620CD"\n\n'
    '[transaction]\ntime_to_live_ms = 100_000\nstatus_timeout_ms = 15_000\nnonce = false\n',
    '[account]\ndomain = "wonderland"\n', '[account]\ndomain = "ndb.niue"\n', '[account]\npublic_key = "ed0120..."\n',
    'chain = "c"\nnetwork_id_file = "id"\ntorii_api_url = "http://127.0.0.1:1/"\nprivate_key = "p"\npublic_key = "q"\n',
    'chain = "c"\nchain = "d"\n[account]\ndomain = "a.b"\n', '[account]\ndomain = "a.b"\ndomain = "a.c"\n', '[account]\ndomain = a.b\n',
    '[account]\r\ndomain = "a.b"\r\n', '[account\ndomain = "a.b"\n', '[account]\ndomain = "a.b\n', "[account]\ndomain = 'a.b'  # c\n",
]


# For the report of 1.1.8: which of several faults it shows, and every message.
REPORTS = [
    # structure before keys and scalars, those before numbers, each in its order
    'a = "\\q"\nb = [', 'a = yes\n[b', 'a = 1e999\nb = yes', 'a = 1\na = 2\nb = yes', 'a = yes\na = 2\na = 3',
    'a = 1\na = 2\nb = 1e999', 'a = 1e999\na = 2', '"\\q" = yes', '[a."\\q"]\nb = yes', 'a = 1 2\nb = "\\q"', 'a..b = yes', 'a = \nb = yes',
    # numbers: tables by the bytes of their keys, arrays in order
    'b = 99999999999999999999\na = 9223372036854775808', '[z]\nx = 1e999\n[a]\ny = 0x', 'z = [1, 1_a]\n[a]\nb.c = 1e400',
    '"\\u0062" = 1e999\na1 = 0x', '"é" = 1e999\nz = 0x', 'a = {d = 1e999, c = 0x}', '[[a]]\nx = 1\n[[a]]\nc = 1e999\nb = 0x\n[[a]]\na = 9223372036854775808',
    'b.a = 0x\na.z = 1e999', '"" = 0x\n"a" = 1e999', 'ab = 0x\na = 1e999', 'a-b = 0x\na = {b = 1e999}', 'a = [[1, 1e999], 0x]', 'b = 1\na = {}\nc = [{}, {x = {y = 0x}}]',
    # a refused [[header]] is reported when its table ends
    'a = 1\n[[a]]\nb = yes', 'a = 1\n[[a]]\nb = 1\nb = 2', 'a = 1\n[[a]]\nb = 1\n[b."\\q"]', 'a = 1\n[[a]]\nb = 1\n[c]\nd = yes', 'a = 1\n[[a.b]]\nc = yes',
    '[a]\n[[a]]\nx = yes', '[[a]]\n[[a.b]]\n[a.b]\nx = 1', 'a = 1\n[[a]]\n', 'a = 1\n[[a]]\n[[a]]\nx = yes', '[[a.b]]\n[[a]]\n', 'a = {}\n[[a.b]]\nx = yes',
    'a = 1\n[[a]]\nb = 1e999', 'a = 1\n[a]\nb = yes', 'a = 1\n[[a]]\n[b]\nx = 1\nx = 2', 'a = [1]\n[[a]]\nb = 1',
    # inline tables: a pair is stored before the next one is read
    'a = {b = 1, b = 2, c = yes}', 'a = {b = yes, b = 2}', 'a = {b = 1, b.c = yes}', 'a = {b = 1, b.c = 2, d = [}', 'a = {b.c = 1, b = {}}', 'a = {b = {c = 1}, b.d = 1, e = "\\q"}',
    'a = {b = {c = 1, c = 2}, b = 1}', 'a = [{b = 1, b = 2}, yes]', 'a = {b.c = 1, b.c = 2}', 'a = {b.c = 1, b.d.e = 2, b.d = 3}',
    # brackets, commas, equals
    'a = [1, # c\n', 'a = [1\n# c\n\n', 'a = {b = 1 # c\n', 'a = [{b = [', 'a = {b', 'a = {b =', 'a = {b.', 'a = {', 'a = [', 'a = [[]', '[a # c\n', '[a.# c\nb = 1', '[ # c\rb = 1', '[]\nb = 1\nb = 2',
    '[.a]\n', '[a.]\nb = 1', '[[a]\n', '[[a] ]', '[ [a]]', '[a]]', '[a] b', '[a b]', '[a=b]', '[a', '[', '[[', '[a\nb = yes', '[\nb = yes', ']', '= 1', '=', ', = 1', '{', '}', 'a', 'a.', 'a. = 1', '.a = 1', '.', '. = 1', 'a b = 1', 'a = = 1',
    'a = ,', 'a = }', 'a = ]', 'a = [,]', 'a = [1,,2]', 'a = [1 2]', 'a = [1 = 2]', 'a = [=]', 'a = [}]', 'a = [1}]', 'a = [1 {}]', 'a = {,}', 'a = {b,}', 'a = {b = ,}', 'a = {b = 1,,}', 'a = {b = 1, = 2}', 'a = {= 1}', 'a = {b = = 1}', 'a = {b = 1 = 2}',
    'a = {b}', 'a = {b = }', 'a = {b = 1 c = 2}', 'a = {b c = 1}', 'a = {{}}', 'a = {[}', 'a = {b {}}', 'a = {b = 1 {}}', 'a = {b = 1 []}', 'a = {]}', 'a = {b ]}', 'a = {b = ]}', 'a = {b = 1 ]}', 'a = {b = 1}}', 'a = {b = 1} c', 'a = {.b = 1}', 'a = {b.. = 1}',
    'a = {\nb = 1,\n}', 'a = {b\n=\n1}', 'a = [1] 2', 'a = 1 # c\x01d', '# c\x7f', 'a = [ # \x01\n]', 'a = "b" "c"', "a = 'b'c", 'a = "b', "a = 'b\nc = 1", 'a = """b""', "a = '''b", "a = '''b''''''", '"""a""" = 1', "'''a''' = 1", '"a = 1', "a.'b = 1",
    'a@b = 1', 'a.é@.b = 1', 'é = 1', '[a.b!c]', '"\x01\x02" = 1', 'a = "b\x01\x7fc"', "a = 'b\x01'", 'a = """b\x01\x02\n"""', "a = '''b\x01'''",
    # carriage returns
    'a = 1\r', 'a = 1 # c\rb', '# c\r', '\r', 'a = [1,\r2]', 'a = {b = 1\r}', "a = '''\r'''", "a = '''\r\n\r'''", 'a = """\\\rb"""', 'a = """\\ \r\n \r x"""', 'a = """b\r"""', 'a = """\\ b"""', 'a = """\\  """', 'a = "\r"', "a = '\r\n'",
    # escapes
    *('a = "' + e + '"' for e in ('\\x4', '\\x', '\\xg0', '\\x41', '\\u004', '\\ud800', '\\udfff', '\\U00110000', '\\U0010ffff', '\\U0010fff', '\\Uffffffff', '\\', '\\e', '\\a', '\\ ', 'é\\q', '\\é')),
    # characters of several bytes before and under the carets
    'é = yes', '"é" = "a" b', 'a = é', 'é', 'a = [é é]', 'a = 1 é', "'é' = 1\n'é' = 2", 'a = "é\x01"', '"é".b = 1\n"é" = 2', '\ufeffa = yes', '\ufeff[b', '\ufeff',
    *('a = ' + v + '\na.b = 1' for v in ('1', '1.5', '"s"', 'true', '07:32', '[1]', '{}')), *('a = ' + v + '\n[a.b]\n' for v in ('1', '1.5', '"s"', 'true', '07:32', '[1]', '{}')),
    *('x = {a = ' + v + ', a.b = 1}' for v in ('1', '1.5', '"s"', 'true', '07:32', '[1]', '{}')), '[[a]]\n[a.b]\n[a.b.c]\n[a.b]', '[[a]]\na.b = 1\n', '[[a.b]]\n[a]\nb.c = 1\nb.c = 2',
    'a = [{' + '.'.join(['k'] * 81) + ' = 1}]', 'a = [{b = [{' + '.'.join(['k'] * 81) + ' = 1}, yes]}]', 'a = [{' + '.'.join(['k'] * 80) + ' = 1}]',
    # bytes after a `_` that no digit check looks at
    'a = 1_0\x00', 'a = 1_0\x00\na = 2', 'a = 1_0\x01\nb = yes', 'a = [1_2\x7f, 1e999]', 'a = 1_0é', 'a = {b = 1_0\x01, b = 2}',
    # Rust stops reading an exponent once it is 65536 or more: this is 1e-6
    'a = 0.' + '0' * 70005 + '1e700006',
    # numbers and words
    *('a = ' + v for v in (
        '170141183460469231731687303715884105727|170141183460469231731687303715884105728|340282366920938463463374607431768211455|340282366920938463463374607431768211456|'
        '-170141183460469231731687303715884105728|-170141183460469231731687303715884105729|18446744073709551615|+18446744073709551616|+9_223_372_036_854_775_808|-9_223_372_036_854_775_809|'
        '0x7fffffffffffffff|0x8000_0000_0000_0000|0xffffffffffffffff|0x10000000000000000|0xffffffffffffffffffffffffffffffff|0x100000000000000000000000000000000|0x0000000000000000000000000000000000000000001|'
        '0o3777777777777777777777777777777777777777777|0o4000000000000000000000000000000000000000000|0x|0o|0b|1_a|1_a_f|1_a_g|9999999999999999999999999999999999999999999999|'
        'b"|b\'\'\'|b"""|b\'|x y"|x y|.5|+.5|-.5|.|+.|1.|1.e5|1.5e|1e|1e+|1e+_|1_|_1|1__2|+_1|1._5|1.5_|1_.5|1e_5|1e5_|0_1|00|-00|01|01.5|00.5|0.5.5|1.5x|1e5x|0d1|0D1|0X1|0O1|0B1|0x-1|0x+1|+0x1|-0b1|0xg|0o8|0b2|0x1g|0x_1|0x1_|0x1__2|0x1 2|1a|1 2|1.5 2|++1|+-1|+|-|+a|+ 1|'
        '+inf|+infx|+Inf|-nanx|nanx|Inf|NaN|inf x|True|tru|truex|true x|FALSE|fals|T|yes|@|1979-13-01|1979-00-01|1979-02-29|1980-02-30|1979-04-31|1979-01-32|1979-01-00|197-01-01|19790-01-01|1979-1-01|1979-01-1|1979-|1979-01|1979-01-|1979--01|1979-01x01|1979-01-01x|1979-01-01T|1979-01-01Tx|'
        '1979-01-01T1|1979-01-01T1:00|1979-01-01T10:0|1979-01-01T24:00|1979-01-01T10:60|1979-01-01T10:00:61|1979-01-01T10:00:0|1979-01-01T10:00:|1979-01-01T10:00:00.|1979-01-01T10:00:00.x|1979-01-01T10:00:00x|1979-01-01T10:00:00+|1979-01-01T10:00:00+01|1979-01-01T10:00:00+1:00|'
        '1979-01-01T10:00:00+01:0|1979-01-01T10:00:00+24:00|1979-01-01T10:00:00-01:60|1979-01-01T10:00:00+01:|1979-01-01T10:00Zx|1979-01-01T10:00+01:00x|1979-01-01T10:00Z|1979-01-01t10:00z|07:32x|07:32Z|07:|7:32|07:3|24:00|07:60|07:32:61|07:32:0|07:32:|07:32:00.|1979-01-01 10:00|1979-01-01  10:00|1979-01-01 x|'
        '-1979-01-01|+07:32|2000-02-29|1900-02-29|2000-02-30|0000-02-29').split('|')),
]



def handwritten():
    values = [v for line in VALUES.split("\n") for v in line.split("|")] + STRINGS
    for v in values:
        yield "a = " + v
        yield "[t]\na = " + v + "\nb = 2\n"
        yield "a = [0, " + v + " ]"
        yield "a = {b = " + v + ", c = 1}"
    yield from DOCUMENTS
    yield from CLIENTS
    yield from REPORTS
    for n in (1, 2, 78, 79, 80, 81, 82):
        yield deep(n, "[", "]")
        yield deep(n, "[", "]", "")
        yield deep(n, "{b=", "}")
        yield deep(n, "[", "", "")
        yield ".".join(["k"] * n) + " = 1"
        yield "[" + ".".join(["k"] * n) + "]"
        yield "[[" + ".".join(["k"] * n) + "]]"
        yield "a = {" + ".".join(["k"] * n) + " = 1}"
        yield "[" + ".".join(["k"] * n) + "]\n" + ".".join(["k"] * n) + " = " + "[" * n + "]" * n
    yield deep(40, "[{b=", "}]")
    yield "a = " + "9" * 400 + ".0"
    yield "a = " + "9" * 308 + ".0"
    yield "a = 0." + "0" * 400 + "1e700"
    yield "a = 0." + "0" * 400 + "1e710"
    limit = str(2**1024 - 2**970)
    yield "a = " + limit + ".0"
    yield "a = " + limit + ".000001"
    yield "a = " + str(int(limit) - 1) + ".999"
    yield "a = " + limit[0] + "." + limit[1:] + "e308"
    yield "\n".join("k%d = %d" % (i, i) for i in range(300))
    yield "\n".join("[[k]]\nv = %d" % i for i in range(100)) + "\nv = 1"
    yield "\n".join("# %d" % i for i in range(120)) + "\nx"


def cut_and_changed():
    for text in RICH:
        data = text.encode()
        for i in range(len(data)):
            try:
                yield data[:i].decode()
            except UnicodeDecodeError:
                pass
            for b in b'\n"\'].=,\x01':
                try:
                    yield (data[:i] + bytes([b]) + data[i + 1:]).decode()
                except UnicodeDecodeError:
                    pass
            try:
                yield (data[:i] + data[i + 1:]).decode()
            except UnicodeDecodeError:
                pass


KEYS = ['a', 'b', 'c', '"a"', "'b'", '"b c"', '1', 'a-b', '""', '"\\u0061"']


def key(r):
    n = 1 + min(3, int(r.expovariate(1.2)))
    return '.'.join(r.choice(KEYS[:6] if r.random() < .9 else KEYS) for _ in range(n))


def value(r, pool, depth=0):
    x = r.random()
    if x < .15 and depth < 3:
        sep = r.choice([',', ', ', ',\n', ' , #c\n'])
        body = sep.join(value(r, pool, depth + 1) for _ in range(r.randrange(4)))
        return '[' + r.choice(['', ' ', '\n']) + body + r.choice(['', ',', '\n', ' ']) + ']'
    if x < .35 and depth < 3:
        sep = r.choice([',', ', ', ', ', ',\n'])
        body = sep.join(key(r) + r.choice(['=', ' = ']) + value(r, pool, depth + 1) for _ in range(r.randrange(4)))
        return '{' + r.choice(['', ' ']) + body + r.choice(['', '', '', ' ', ',', '\n']) + '}'
    if r.random() < .9:
        return r.choice(['1', '-7', '1_000', '0x1F', '1.5', '-1e400', 'inf', 'true', '"x"', "'y'", '"\\n"', '1979-05-27', '07:32:00',
                         '"""\nq\r\nz"""', "'''m\r\nn'''", '07:32', '"\\e"'])
    return r.choice(pool)


def generated(count, seed):
    r = random.Random(seed)
    pool = [v for line in VALUES.split("\n") for v in line.split("|")] + STRINGS
    for _ in range(count):
        lines = []
        for _ in range(r.randrange(1, 9)):
            x = r.random()
            if x < .3:
                lines.append('[' + key(r) + ']')
            elif x < .42:
                lines.append('[[' + key(r) + ']]')
            elif x < .47:
                lines.append('# c')
            else:
                lines.append(r.choice(['', ' ']) + key(r) + r.choice(['=', ' = ']) + value(r, pool) + r.choice(['', '', ' # c']))
        text = r.choice(['\n', '\n', '\r\n']).join(lines) + r.choice(['', '\n'])
        if r.random() < .15:
            i = r.randrange(len(text) + 1)
            text = text[:i] + r.choice(['\r', '\x00', '[', ']', '"', '=', ',', '\n', 'é', '#', '.', '\\', "'"]) + text[i:]
        yield text
