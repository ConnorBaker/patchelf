"""Compile the selected wire-validity proof against authenticated ordinary fitting and 027b prefixes."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
archive_path = "research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/equal-spelling-direct/matched-build/research-sources.tar.gz"
archive_revision = "5e79298f263dd5f2ff5988be612a022ca522abdd"
original_hash = "7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
output_hash = "dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc"
names = """CanonicalModel CanonicalSections CanonicalSource DecodedFrame ModeImage ModeValidator
NativeHeaderFrame NoteMemoryView OriginalFacts PoolSliceRead PoolSource ProjectedSpellingPool
RetagGeometry RetagValid RetagValidation RewriteFrame RewriteRange ShapeUpdate TagCellRead TagMapRead""".split()
sha = lambda data: hashlib.sha256(data).hexdigest()
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk",required=True,type=Path)
parser.add_argument("--lower",required=True,type=Path)
parser.add_argument("--fitting",required=True,type=Path)
parser.add_argument("--bash",type=Path,default=Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash"))
parser.add_argument("--stage",type=Path,help="retain compiled proof prefix at a new path")
args = parser.parse_args()
sdk,lower,fitting = map(Path.resolve,[args.sdk,args.lower,args.fitting])
repo = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],cwd=here,text=True).strip())
archive = subprocess.check_output(["git","show",archive_revision+":"+archive_path],cwd=repo)
def exercise(d):
    env = os.environ | {"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":os.pathsep.join(map(str,[d,fitting,lower]))}
    def run(*argv,**k):
        return subprocess.run(argv,cwd=d,env=env,check=True,**k)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tf:
        for name in names:
            (d/(name+".lean")).write_bytes(tf.extractfile(name+".lean").read())
    run("patch","-s","-p1","-i",here/"selected.patch")
    for name in names:
        source=d/(name+".lean")
        source.write_text(re.sub(r"^set_option (?:maxHeartbeats|maxRecDepth|linter\.[\w.]+) .*\n","",source.read_text(),flags=re.M))
    shutil.copy(here.parent/"retained/OrdinaryFitFields.lean",d)
    for name in ("OrdinaryValidity","ValidityRun"):shutil.copy(here/(name+".lean"),d)
    vertices=set(names)|{"OrdinaryFitFields","OrdinaryValidity","ValidityRun"}
    edges={n:{m for m in re.findall(r"^(?:public )?import (?:all )?(\S+)",(d/(n+".lean")).read_text(),re.M) if m in vertices} for n in vertices}
    def build(n):
        log=d/(n+".log")
        with log.open("w") as f:
            try:run(sdk/"lean","-DwarningAsError=true","-o",n+".olean",n+".lean",stdout=f,stderr=subprocess.STDOUT)
            except subprocess.CalledProcessError:
                print(log.read_text(),flush=True)
                raise
    done=set()
    while done!=vertices:
        ready=[n for n in vertices-done if edges[n]<=done]
        assert ready
        with ThreadPoolExecutor(5) as workers:list(workers.map(build,ready))
        done.update(ready)
    run(sdk/"leanchecker","OrdinaryValidity")
    shutil.copy(here/"Audit.lean",d)
    run(sdk/"lean","-DwarningAsError=true","Audit.lean")
    source=args.bash.read_bytes()
    assert sha(source)==original_hash
    # Increase only sh_size of .dynamic. There are unused rows following its terminator.
    off,=struct.unpack_from("<Q",source,40)
    stride,n=struct.unpack_from("<HH",source,58)
    dyn,=[i for i in range(off,off+stride*n,stride) if struct.unpack_from("<I",source,i+4)[0]==6]
    def altered(name,at,old,new):
        data=bytearray(source)
        assert struct.unpack_from("<Q",data,at)==(old,)
        struct.pack_into("<Q",data,at,new)
        p=d/name;p.write_bytes(data);return p
    rpath=altered("original-rpath",1043128,29,15)
    overlap=altered("declared-overlap",dyn+32,0x230,0x240)
    failures=d/"cases.json"
    cases=[]
    for p,reason,valid in [(args.bash.resolve(),"accepted",True),(rpath,"accepted",True),
                             (overlap,"overlapping original sections",False)]:
        out=d/("out-"+p.name);sentinel=b"original destination";out.write_bytes(sentinel)
        report=run(sdk/"lean","--run","ValidityRun.lean",p,"$ORIGIN/../lib",out,reason,capture_output=True,text=True).stdout.strip()
        assert report.endswith("true true" if valid else "false false"),report
        assert (sha(out.read_bytes())==output_hash if valid else out.read_bytes()==sentinel)
        cases.append({"source_sha256":sha(p.read_bytes()),"message":report,"destination_sha256":sha(out.read_bytes())})
    failures.write_text(json.dumps(cases,indent=2)+"\n")
    assert sha(args.bash.read_bytes())==original_hash
    run("python3","-B",here.parent/"retained/bindings.py",sdk,d/"bindings.json.gz","OrdinaryValidity","ValidityRun",
        "--prefix",d,"--prefix",fitting,"--prefix",lower)
    entries=json.loads(gzip.decompress((d/"bindings.json.gz").read_bytes()))
    record=here/"bindings.json.gz"
    if record.exists():
        assert entries==json.loads(gzip.decompress(record.read_bytes()))
    print(json.dumps(cases,indent=2))
if args.stage:
    path=args.stage.resolve();path.mkdir();exercise(path)
else:
    with tempfile.TemporaryDirectory(prefix="patchelf-fitting-validation-") as tmp:exercise(Path(tmp))
