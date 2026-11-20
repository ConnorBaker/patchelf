"""Measure both DYNAMIC declarations and reopen six controlled ABI field variants."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ("source", "editor", "project", "lake", "loader", "out"):
    parser.add_argument("--" + key, type=Path, required=True)
args = parser.parse_args()
dst = args.out.resolve()
dst.mkdir()
source, editor, loader = map(Path.resolve, (args.source, args.editor, args.loader))
digest = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
assert digest(source) == "4ba7da03ea279cbad9e1b623e2944076ca5713bf3e1deaa9a6fe6b874ecae98b"
assert digest(editor) == "0cc7c95433e01cdbc5a50990e5a7af2adec57e1b79cf78fac3f42440dd6f4827"
lean = [args.lake.resolve(), "env", "lean", "-DwarningAsError=true", "--run", Path(__file__).with_name("Read.lean").resolve()]
def check(argv):
    return subprocess.check_output(argv, cwd=args.project, text=True, timeout=90)
middle, raw = dst/"middle", dst/"raw"
check([editor,"--set-soname","joint.so","--output",middle,source])
check([*lean,"emit",middle,raw])
def layout(data):
    ph, sh = struct.unpack_from("<QQ",data,32)
    ps, pc, ss, sc = struct.unpack_from("<HHHH",data,54)
    offset, = [ph+i*ps for i in range(pc) if struct.unpack_from("<I",data,ph+i*ps)[0] == 2]
    section, = [sh+i*ss for i in range(sc) if struct.unpack_from("<I",data,sh+i*ss+4)[0] == 6]
    po, = struct.unpack_from("<Q",data,offset+8)
    fs, ms = struct.unpack_from("<QQ",data,offset+32)
    so, size = struct.unpack_from("<QQ",data,section+24)
    def nulls(start,length):
        return [i for i in range(length//16) if struct.unpack_from("<Q",data,start+16*i)[0] == 0]
    return offset, dict(program=[po,fs,ms],section=[so,size],program_nulls=nulls(po,fs),section_nulls=nulls(so,size))
data = raw.read_bytes()
offset, initial = layout(data)
assert initial["program"][1:] == [528,528] and initial["section"][1] == 544
cases = {}
files = []
for fs,ms in ((528,528),(528,544),(543,544),(544,543),(544,544),(545,545)):
    changed = bytearray(data)
    struct.pack_into("<QQ",changed,offset+32,fs,ms)
    file = dst/f"{fs}-{ms}"
    file.write_bytes(changed)
    files.append(file)
    cases[file.name] = dict(sha256=digest(file), loader=check([loader,file,"--version"]).strip())
lines = check([*lean,"observe",middle,*files]).splitlines()
for file,line in zip(files,lines,strict=True):
    cases[file.name]["production_readers"] = line
print(json.dumps(dict(source=digest(source), editor=digest(editor), loader=digest(loader), middle=layout(middle.read_bytes())[1],
                      intermediate=digest(middle), raw=digest(raw), raw_layout=initial, cases=cases),indent=2))
