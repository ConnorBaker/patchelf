"""Challenge the ordinary parser's separately name-selected .dynstr bound."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for option in ("lean", "imports", "patchelf", "fixture", "out"):
    p.add_argument("--"+option,type=Path,required=True)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
work=Path(tempfile.mkdtemp(prefix="named validation pool ",dir=a.out.resolve()))
src=(a.fixture/"split-consumer").read_bytes()
sha=lambda data:hashlib.sha256(data).hexdigest()
assert sha(src)=="345d785492630460430b0d23e023ef6c83540c7a02347bd78c0e8cddcbe9bd35"
b=bytearray(src)
so=struct.unpack_from("<Q",b,40)[0]
old,new=so+64*5,so+64*26
assert struct.unpack_from("<I",b,old+4)[0]==struct.unpack_from("<I",b,new+4)[0]==3
b[old:old+4],b[new:new+4]=b[new:new+4],b[old:old+4]
struct.pack_into("<Q",b,new+32,157)
source=work/"before";source.write_bytes(b);source.chmod(0o755)
dst=work/"after";sentinel=work/"public";sentinel.write_bytes(b"sentinel")
helper=work/"StoredResult.lean"
helper.write_text("""import Patchelf.Elf.StoredNeeded
import Patchelf.Elf.Validate
open Patchelf.Elf
def main (args : List String) : IO Unit := do
  let [source, output] := args | throw (IO.userError "source output")
  let b ← IO.FS.readBinFile source
  let before ← IO.ofExcept ((parse b).mapError reprStr)
  IO.println s!"source {repr (validateElfFile before.elf)}, named {before.elf.dynstr.map fun s => s.bytes.size}"
  let x ← IO.ofExcept (StoredNeeded.set b [("libalpha.so".toUTF8,"2.34".toUTF8)])
  IO.FS.writeBinFile output x.val
  IO.println s!"Useful yes, target parse {repr ((parse x.val).map (fun _ => ()))}"
""")
env={k:v for k,v in os.environ.items() if k in ("PATH","HOME","TMPDIR","LANG","LC_ALL")}
def run(args,extra=None):
    return subprocess.run(args,cwd=work,env=env|(extra or {}),capture_output=True,text=True)
proof=run([a.lean.resolve(),"-DwarningAsError=true","-DmaxHeartbeats=200000","--run",helper,source,dst],
          {"LEAN_PATH":str(a.imports.resolve())})
assert proof.returncode==0 and "source Except.ok (), named (some 157)" in proof.stdout and "target parse Except.error (Patchelf.Elf.ParseError.dynamicWellFormedFailed)" in proof.stdout,(proof.stdout,proof.stderr)
assert struct.unpack_from("<Q",dst.read_bytes(),64896)[0]==174
world=work/"new-provider";world.mkdir()
oldworld=(a.fixture/"original").resolve()
shutil.copy(oldworld/"libalpha.so",world/"2.34")
shutil.copy(oldworld/"libbeta.so",world/"libbeta.so")
dst.chmod(0o755)
for path,libs in ((source,oldworld),(dst,world)):
    r=run([path],{"LD_LIBRARY_PATH":str(libs),"LD_BIND_NOW":"1"})
    assert r.returncode==0,r.stderr
public=run([a.patchelf.resolve(),"--replace-needed","libalpha.so","2.34","--output",sentinel,source])
assert public.returncode and "dynamicWellFormedFailed" in public.stderr and sentinel.read_bytes()==b"sentinel"
record=dict(base_sha256=sha(src),input_sha256=sha(source.read_bytes()),output_sha256=sha(dst.read_bytes()),
            request=["libalpha.so","2.34"],runtime_and_section_index=174,named_pool_size=157,
            old_provider_sha256=sha((oldworld/"libalpha.so").read_bytes()),new_provider_sha256=sha((world/"2.34").read_bytes()),
            old_native_exit=0,new_native_exit=0,certified_direct=proof.stdout.strip(),public_exit=public.returncode,
            public_stderr=public.stderr.strip(),destination_unchanged=True,patchelf_sha256=sha(a.patchelf.read_bytes()))
(work/"named-pool-control.json").write_text(json.dumps(record,indent=2)+"\n")
print(work/"named-pool-control.json")
