"""Exercise both orientations of a per-view shrink request on the recorded i386 fixture."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("world", "editor", "reference", "qemu", "sysroot"):
    parser.add_argument(arg, type=Path)
parser.add_argument("--provider-directory", type=Path, help="An unused absolute path of exactly nine ASCII bytes; check all four sets of available providers")
args = parser.parse_args()
sha = lambda data: hashlib.sha256(data).hexdigest()
source = (args.world / "aa").read_bytes()
assert sha(source) == "69f8cd1e0d751499e3cdd9e363308adc99ea373be68cf1530b1a10b597f67736"
coords = ((0x3f54,0x1000),(0x6f54,0x5000))
def path_cell(data, table):
    for at in range(table,table+160,8):
        tag,index = struct.unpack_from("<II",data,at)
        if tag == 29:
            return at+4,index
        if tag == 0:
            break
    raise ValueError("missing RUNPATH")
def observe(path):
    data = path.read_bytes()
    paths = []
    for table,pool in coords:
        _,index = path_cell(data,table)
        paths.append(data[pool+index:data.index(0,pool+index)].decode())
    native = [subprocess.run([args.qemu,"-L",args.sysroot,*flags,path],env={"PATH":"/usr/bin:/bin"},
                             capture_output=True,timeout=20).returncode for flags in
              ([],["-E","LD_LIBRARY_PATH="+str(path.parent/"a")],["-E","LD_LIBRARY_PATH="+str(path.parent/"b")])]
    return dict(file=sha(data),paths=paths,guest=native)
opaque = b"/absent/a"
assert not Path(opaque.decode()).exists()
records = []
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    for name in ("a","b"):
        shutil.copytree(args.world/name,work/name)
    if args.provider_directory:
        probe = args.provider_directory
        spelling = str(probe).encode("ascii")
        assert probe.is_absolute() and len(spelling) == 9
        probe.mkdir(mode=0o700)
    else:
        probe = None
        spelling = opaque
    try:
        for role_mask in ((False,False),(True,False),(False,True),(True,True)):
            original = bytearray(source)
            witness = bytearray(source)
            for role, (absent,(table,pool)) in enumerate(zip(role_mask,coords)):
                pos,index = path_cell(source,table)
                assert source[pool] == 0 and source[pool+index:pool+index+10] == b"$ORIGIN/a\0"
                if probe:
                    lib = ("libchoice.so","libsecond.so")[role]
                    if absent:
                        (probe/lib).unlink(missing_ok=True)
                    else:
                        shutil.copy2(args.world/"a"/lib,probe/lib)
                if absent or probe:
                    for image in (original,witness):
                        image[pool+index:pool+index+9] = spelling
                if absent:
                    struct.pack_into("<I",witness,pos,0)
            inp,alt = work/"in", work/"witness"
            for file,image in [(inp,original),(alt,witness)]:
                file.write_bytes(image)
                file.chmod(0o755)
            row=dict(source=observe(inp),witness=observe(alt))
            assert row["witness"]["paths"] == ["" if absent else spelling.decode() if probe else "$ORIGIN/a" for absent in role_mask]
            for name,editor in [("candidate",args.editor),("upstream",args.reference)]:
                dest=work/"output"
                dest.write_bytes(b"sentinel")
                dest.chmod(0o755)
                q=subprocess.run([editor,"--shrink-rpath","--output",dest,inp],capture_output=True)
                if q.returncode:
                    assert dest.read_bytes()==b"sentinel"
                row[name]=dict(status=q.returncode,error=q.stderr.decode().strip(),
                               output=None if q.returncode else observe(dest))
            assert inp.read_bytes()==original
            records.append(row)
    finally:
        if probe:
            for lib in ("libchoice.so","libsecond.so"):
                (probe/lib).unlink(missing_ok=True)
            probe.rmdir()
print(json.dumps(dict(editor=sha(args.editor.read_bytes()),reference=sha(args.reference.read_bytes()),cases=records),indent=2))
