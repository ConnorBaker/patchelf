"""Build a real cached native consumer, then invoke the staged certificate and the production CLI."""
import argparse,hashlib,json,os,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for field in ("lean","production","imports","fixture","output"):
    p.add_argument("--"+field,type=Path,required=True)
a=p.parse_args()
lean,prod,imports,fixture,out=(x.resolve() for x in vars(a).values())
out.mkdir(parents=True,exist_ok=False)
exe=prod/"lean/.lake/build/bin/patchelf"
env={k:v for k,v in os.environ.items() if k in ("PATH","HOME","TMPDIR","LANG","LC_ALL")}
env["LEAN_PATH"]=os.pathsep.join(map(str,[imports,prod/"lean/.lake/build/lib/lean",prod/"lean/.lake/packages/Cli/.lake/build/lib/lean"]))
def run(args,cwd,extra=None):
    return subprocess.run(args,cwd=cwd,env=env|(extra or {}),capture_output=True)
def checked(args,cwd,extra=None):
    proc=run(args,cwd,extra)
    if proc.returncode: raise RuntimeError(proc.stderr.decode(errors="replace"))
    return proc
def sha(data):
    return hashlib.sha256(data).hexdigest()
checked(["cc","-Wl,--build-id=none,--section-start,.interp=0x1000","-Wl,-rpath,$ORIGIN",
         fixture/"main.c","-L"+str(fixture/"original"),"-lalpha","-lbeta","-o","spaced"],out)
checked([exe,"--build-resolution-cache","--output","with-note","spaced"],out)
checked(["strip","--strip-debug","-o","cached","with-note"],out)
base=(out/"cached").read_bytes()
so=struct.unpack_from("<Q",base,40)[0]
count,sd=struct.unpack_from("<HH",base,60)
shstr=struct.unpack_from("<Q",base,so+sd*64+24)[0]
idx=next(i for i in range(count) if base.startswith(b".note.nixos.ldcache\0",shstr+struct.unpack_from("<I",base,so+64*i)[0]))
def alias(offset):
    b=bytearray(base);struct.pack_into("<Q",b,so+64*idx+24,offset)
    return bytes(b)
report={}
for label,data,want in [("actual-cache",base,True),("header-alias",alias(0),False),
                        ("live-name-alias",alias(base.index(b"libalpha.so\0")),False)]:
    w=out/label;w.mkdir()
    source=w/"input.elf";source.write_bytes(data);source.chmod(0o755)
    (w/"old").write_bytes(b"libalpha.so");(w/"new").write_bytes(b"alpha.so")
    sentinel=b"stored destination sentinel";(w/"certified").write_bytes(sentinel)
    if not want:(w/"public").write_bytes(sentinel)
    witness=run([lean,Path(__file__).with_name("CacheRun.lean").resolve()],w,dict(
        NEEDED_INPUT="input.elf",NEEDED_OLD="old",NEEDED_NEW="new",NEEDED_OUTPUT="certified"))
    actual=run([exe,"--replace-needed","libalpha.so","alpha.so","--output","public","input.elf"],w)
    assert (witness.returncode==0)==(actual.returncode==0)==want
    target=(w/"public").read_bytes();assert target==(w/"certified").read_bytes() and source.read_bytes()==data
    row=dict(input=sha(data),witness=witness.returncode,public=actual.returncode)
    if want:
        checked([source],w,dict(LD_LIBRARY_PATH=str(fixture/"original"),LD_BIND_NOW="1"))
        checked([w/"public"],w,dict(LD_LIBRARY_PATH=str(fixture/"suffix"),LD_BIND_NOW="1"))
        row.update(output=sha(target),native_before=0,native_after=0)
    else:
        assert target==sentinel
        row.update(diagnostic=actual.stderr.decode().strip(),preserved_destination=True)
    report[label]=row
(out/"cache.json").write_text(json.dumps(dict(writer=sha(exe.read_bytes()),cases=report),indent=2)+"\n")
print(out/"cache.json")
