"""Cross SONAME, path and dependency requests on real little- and big-endian DSOs."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser()
for arg in ("arm", "s390x", "candidate", "prior", "upstream"):
    parser.add_argument("--" + arg, type=Path, required=True)
parser.add_argument("--extended", action="store_true", help="Exercise counted and compound SONAME requests")
parser.add_argument("--native", type=Path, help="Additional host DSO for the same cases")
parser.add_argument("--arm-ld", help="GNU ld with the armelf_linux_eabi emulation")
a = parser.parse_args()
digest = lambda data: hashlib.sha256(data).hexdigest()

def roles(data):
    wide = data[4] == 2
    prefix = "<" if data[5] == 1 else ">"
    word = "Q" if wide else "I"
    get = lambda pattern, pos: struct.unpack_from(prefix + pattern, data, pos)
    ph, sh = get(word * 2, 32 if wide else 28)
    ps, pn, ss, sn = get("HHHH", 54 if wide else 42)
    sections = [get("IIQQQQIIQQ" if wide else "IIIIIIIIII", sh+i*ss) for i in range(sn)]
    programs = [get("IIQQQQQQ" if wide else "IIIIIIII", ph+i*ps) for i in range(pn)]
    tables = [(row[2],row[3],row[5],row[0]) if wide else (row[1],row[2],row[4],row[0]) for row in programs]
    def entries(pos, length):
        pairs = []
        for tag, value in struct.iter_unpack(prefix+word*2, data[pos:pos+length]):
            if tag == 0:
                return pairs
            pairs.append((tag, value))
        raise ValueError("unterminated dynamic table")
    def strings(rows, pos, length):
        out = []
        for tag, value in rows:
            if tag in (1, 14, 15, 29):
                assert value < length
                end = data.index(0, pos+value, pos+length)
                out.append([tag,data[pos+value:end].hex()])
        return out
    section, = [row for row in sections if row[1] == 6]
    linked = sections[section[6]]
    start, _, length, _ = next(row for row in tables if row[3] == 2)
    runtime = entries(start,length)
    address = dict(runtime)[5]
    size = dict(runtime)[10]
    mapped, = [offset+address-vaddr for offset,vaddr,n,kind in tables
               if kind == 1 and vaddr <= address and address+size <= vaddr+n]
    return {"section":strings(entries(section[4],section[5]),linked[4],linked[5]),
            "runtime":strings(runtime,mapped,size)}

record = {"tools": {k:digest(getattr(a,k).read_bytes()) for k in ("prior","candidate","upstream")},"sources":{}}
with tempfile.TemporaryDirectory() as tmp:
    raw = Path(tmp)/"name"; raw.write_bytes(b"lib\xff.so")
    cases = {"set":[b"--set-soname",b"libX.so"],"raw":[b"--set-soname",b"lib\xff.so"],
             "replacement-char":[b"--set-soname",b"lib\xef\xbf\xbd.so"],
             "raw-response":[b"--set-soname",b"@"+bytes(raw)],
             "raw-path":[b"--set-soname",b"libX.so",b"--set-rpath",b"/lib/\xfe"],
             "triple":[b"--set-soname",b"libX.so",b"--set-rpath",b"/lib/new",b"--replace-needed",b"libc.so.6",b"libx.so.6"],
             "same-needed":[b"--set-soname",b"libX.so",b"--replace-needed",b"libc.so.6",b"libc.so.6"]}
    counted = b"lib\xff.so\x00retained-\xfe-tail"
    if a.extended:
        import os
        response = os.fsencode(tmp) + b"/name-\xfe"
        with open(response, "wb") as stream:
            stream.write(counted)
        cases.update({
            "raw-filename-counted": [b"--set-soname", b"@" + response],
            "missing-raw-filename": [b"--set-soname", b"@" + response + b"-absent"],
            "add-stored": [b"--set-soname", b"libc.so.6", b"--add-needed", b"libz.so.1"],
            "add-new": [b"--set-soname", b"libX.so", b"--add-needed", b"libextra.so"],
            "remove": [b"--set-soname", b"libX.so", b"--remove-needed", b"libc.so.6"],
            "replace-stored": [b"--set-soname", b"libX.so", b"--replace-needed", b"libc.so.6", b"libz.so.1"],
            "raw-all": [b"--set-soname", b"lib\xff.so", b"--set-rpath", b"/lib/\xfe",
                        b"--replace-needed", b"libc.so.6", b"lib\xfd.so"],
            "raw-with-add": [b"--set-soname", b"lib\xff.so", b"--add-needed", b"libz.so.1"],
        })
    arches = ("arm", "s390x", "native") if a.native else ("arm", "s390x")
    for arch in arches:
        src = getattr(a,arch); original=src.read_bytes()
        out = {"sha256":digest(original),"roles":roles(original),"cases":{}}
        record["sources"][arch] = out
        for case, args in cases.items():
            results = {}
            out["cases"][case]=results
            for label in ("prior","candidate","upstream"):
                dst=Path(tmp)/"output";dst.write_bytes(b"sentinel")
                op=subprocess.run([getattr(a,label),*args,b"--output",dst,src],capture_output=True)
                data=dst.read_bytes()
                result={"status":op.returncode,"stderr":op.stderr.decode(errors="backslashreplace").strip().replace(str(raw), "<name-file>"),
                        "sentinel":data==b"sentinel","input_unchanged":src.read_bytes()==original}
                result["stderr"] = result["stderr"].replace(tmp, "<working-directory>")
                assert result["input_unchanged"]
                if not op.returncode:
                    result.update(sha256=digest(data),roles=roles(data))
                    if case == "raw-filename-counted":
                        result["full_counted_payload_present"] = counted + bytes(1) in data
                    if arch == "arm" and a.arm_ld:
                        client = Path(tmp) / "client.so"
                        subprocess.run([a.arm_ld, "-m", "armelf_linux_eabi", "--no-as-needed",
                                        "--allow-shlib-undefined", "-shared", "-u", "zlibVersion",
                                        "-o", client, dst], capture_output=True, check=True)
                        result["link_client"] = roles(client.read_bytes())
                results[label]=result
print(json.dumps(record,indent=2))
