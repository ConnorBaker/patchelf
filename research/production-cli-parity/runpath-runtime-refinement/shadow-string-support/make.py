"""Move the static string table over a shadow-page watch and pre-store a common path."""
from pathlib import Path
import struct
import sys

src, out = map(Path, sys.argv[1:])
b = bytearray(src.read_bytes())
w = lambda pos, value: struct.pack_into("<I", b, pos, value)
u = lambda pos: struct.unpack_from("<I", b, pos)[0]
phoff, shoff = u(28), u(32)
ph = lambda i: phoff + i*32
sh = lambda i: shoff + i*40
p0, p1 = 0x1000, 0x5000
dyn = {u(at):at+4 for at in range(u(sh(10)+16),u(sh(10)+16)+u(sh(10)+20),8)}
assert u(dyn[29]) == 21 and u(dyn[23])==0x8020 and u(dyn[10])==31
for p in (p0,p1):
    b[p+64:p+72] = b[p+32:p+40]
    b[p+31:p+41] = b"$ORIGIN/b\0"
w(dyn[10],41);w(sh(1)+20,41)
w(dyn[23],0x8040);w(sh(6)+12,0x8040);w(sh(6)+16,p0+64)
w(ph(3)+16,72);w(ph(3)+20,72)
static = sh(13)
strings = bytes(b[u(static+16):u(static+16)+u(static+20)])
b[p1+512:p1+512+len(strings)] = strings
w(static+16,p1);w(static+20,512+len(strings))
symtab=u(sh(12)+16)
for i in range(1,u(sh(12)+20)//16):
    pos=symtab+i*16
    if u(pos):w(pos,u(pos)+512)
w(symtab+7*16,29)
def emit(name,data):
    f=out/name;f.write_bytes(data);f.chmod(0o755)
emit("source",b)
s=bytearray(b);s[p0+29]=ord("b");emit("section-only",s)
m=bytearray(s);m[p1+29]=ord("b");emit("mirror",m)
r=bytearray(b);struct.pack_into("<I",r,dyn[29],31);emit("repoint",r)

# Preserve the path and file layout while changing the source alias or stored candidate.
q=bytearray(b);struct.pack_into("<I",q,symtab+7*16,512+1);emit("no-alias",q)
q=bytearray(b);q[p1+39]=ord("c");emit("only-linked-stored",q)
q=bytearray(b)
for base in (p0,p1):
    q[base+31:base+42]=b"X$ORIGIN/b\0"
struct.pack_into("<I",q,dyn[10],42);struct.pack_into("<I",q,sh(1)+20,42)
emit("suffix",q)

# A later one-byte writable LOAD shadows the page holding PT_DYNAMIC and the GOT.
# The original PHT still supplies loader mappings. Both copies of the page
# initially agree, including the words used by actual PLT dispatch.
for mode in ("same", "path", "strtab", "bad", "null", "later-null", "repoint"):
    pages = bytearray(b) + bytearray(0x1000)
    pages[0x6000:0x7000] = b[0x3000:0x4000]
    struct.pack_into("<8I", pages, ph(8), 1, 0x6ff8, 0xaff8, 0xaff8, 1, 1, 6, 4096)
    table = 0x6f54
    if mode in ("path", "bad", "repoint"):
        struct.pack_into("<I", pages, table + 12, 2000 if mode == "bad" else 31)
        if mode == "repoint":
            struct.pack_into("<I", pages, 0x3f60, 31)
    elif mode == "strtab":
        addr = next(i for i in range(table, table+14*8, 8) if struct.unpack_from("<I", pages,i)[0] == 5)
        for loc in (p0, p1):
            pages[loc+256:loc+297] = pages[loc:loc+41]
            pages[loc+256+29] = ord("b")
        struct.pack_into("<I", pages, addr+4, 0x8100)
    elif mode == "null":
        pages[table+8:table+14*8] = pages[table+16:table+15*8]
    elif mode == "later-null":
        for loc in (0x3f54,table):
            path = pages[loc+8:loc+16]
            pages[loc+8:loc+13*8] = pages[loc+16:loc+14*8]
            pages[loc+13*8:loc+14*8] = path
        struct.pack_into("<I", pages, table+13*8, 0)
    emit("dyn-"+mode,pages)
