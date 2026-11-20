"""Test where an index-only RUNPATH replacement preserves borrowed string storage."""
import argparse
import hashlib
import json
import struct
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for key in ("fixture", "cli", "qemu", "sysroot", "out"):
    parser.add_argument("--" + key, type=Path, required=True)
parser.add_argument("--expect", choices=["refused", "index"], default="refused")
a = parser.parse_args()
dest = a.out.resolve()
dest.mkdir(exist_ok=False)
for name in ("a", "b"):
    (dest/name).symlink_to(a.fixture.resolve()/name, target_is_directory=True)
def sha(data): return hashlib.sha256(data).hexdigest()
def get(data, off): return struct.unpack_from("<I", data, off)[0]
def put(data, off, value): struct.pack_into("<I", data, off, value)
def run(*argv): return subprocess.run(argv, capture_output=True, timeout=20)
b = bytearray((a.fixture/"shadow").read_bytes())
assert sha(b) == "df12b32ee3af034824d1b52158f02eba7e19a7a6872d5ffbd052a7d9dfe1315c"
phoff, shoff = get(b, 28), get(b, 32)
ph = lambda i: phoff+i*32
sh = lambda i: shoff+i*40
pools = (0x1000,0x5000)
dyn, sym, originalStrings = sh(10), sh(12), sh(13)
rows = {get(b,o):o+4 for o in range(get(b,dyn+16),get(b,dyn+16)+get(b,dyn+20),8)}
assert get(b,rows[29]) == 21 and get(b,rows[10]) == 31
for pos in pools:
    b[pos+64:pos+72] = b[pos+32:pos+40]
    b[pos+31:pos+41] = b"$ORIGIN/b\0"
put(b,rows[10],41)
put(b,sh(1)+20,41)
put(b,rows[23],0x8040)
put(b,sh(6)+12,0x8040)
put(b,sh(6)+16,pools[0]+64)
put(b,ph(3)+16,72)
put(b,ph(3)+20,72)
start, size = get(b,originalStrings+16), get(b,originalStrings+20)
strings = bytes(b[start:start+size])
b[pools[1]+512:pools[1]+512+size] = strings
put(b,originalStrings+16,pools[1])
put(b,originalStrings+20,512+size)
base, tableSize = get(b,sym+16), get(b,sym+20)
for i in range(tableSize//16):
    at = base+i*16
    if get(b,at):
        put(b,at,get(b,at)+512)
put(b,base+7*16,29)
assert sha(b) == "28a08c63705b9bf0822bb13523b0d05a47eb5a2f0e1a593524009cdfe580c41f"
def observe(name, data):
    path = dest/name
    path.write_bytes(data)
    path.chmod(0o755)
    linked = sh(get(data,sym+24))
    p, n = get(data,linked+16), get(data,linked+20)
    names = []
    for i in range(tableSize//16):
        index = get(data,base+16*i)
        end = data.index(0,p+index,p+n)
        names.append([index, bytes(data[p+index:end]).decode()])
    printed = run(a.cli,"--print-rpath",path)
    symbolText = run("readelf","-sW",path)
    assert printed.returncode == symbolText.returncode == 0
    return dict(sha=sha(data), printed=printed.stdout.decode().strip(), symbols=names,
        readelf=sha(symbolText.stdout), guest=run(a.qemu,"-L",a.sysroot,path).returncode)
report = {"binary": sha(a.cli.read_bytes()), "cases": {}}
def check(name, data, request, error):
    old = observe(name,data)
    edited = bytearray(data)
    put(edited,rows[29],31)
    actual = observe(name+"-index-only", edited)
    assert old["guest"] == 35 and actual["guest"] == 88
    assert old["printed"] == "$ORIGIN/a" and actual["printed"] == request
    assert old["symbols"] == actual["symbols"] and old["readelf"] == actual["readelf"]
    changed = [i for i,(x,y) in enumerate(zip(data,edited)) if x!=y]
    # The complete symbol record array, section linking field, and both pools are untouched.
    assert changed == [16224]
    linked=sh(get(data,sym+24))
    assert all(not (lo <= changed[0] < lo+n) for lo,n in [(base,tableSize),(linked,40),
        (sym,40),(get(data,linked+16),get(data,linked+20)),*( (p,get(data,rows[10])) for p in pools )])
    output=dest/(name+"-published")
    output.write_bytes(b"sentinel")
    result=run(a.cli,"--set-rpath",request,"--output",output,dest/name)
    if a.expect=="refused":
        assert result.returncode==1 and error in result.stderr.decode() and output.read_bytes()==b"sentinel"
    else:
        assert result.returncode==0 and output.read_bytes()==edited
    assert sha((dest/name).read_bytes())==old["sha"]
    report["cases"][name]=dict(before=old,index=actual,changed=changed,
        exit=result.returncode,message=result.stderr.decode().strip(),output=sha(output.read_bytes()))
alias=bytearray(b)
put(alias,sym+24,1)
for i in range(tableSize//16):put(alias,base+16*i,21 if i==7 else 0)
check("linked-static-symbol", alias, "$ORIGIN/b", "shared symbol name")
assert report["cases"]["linked-static-symbol"]["before"]["symbols"][7]==[21,"$ORIGIN/a"]
longer=bytearray(b)
put(longer,base+7*16,513)
for p in pools:longer[p+31:p+42]=b"$ORIGIN/b/\0"
put(longer,rows[10],42)
put(longer,sh(1)+20,42)
check("longer-stored",longer,"$ORIGIN/b/","path replacement requires allocation")
original=observe("print-source",b)
shadow=bytearray(b)
shadow[pools[1]+29]=ord("b")
changed=observe("print-shadow",shadow)
assert original["printed"]==changed["printed"]=="$ORIGIN/a" and [original["guest"],changed["guest"]]==[35,88]
report["print_shadow"]=dict(source=original,shadow=changed,changed=pools[1]+29)
(dest/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")
