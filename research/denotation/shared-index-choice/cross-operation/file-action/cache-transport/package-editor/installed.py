"""Compare real installed-package ADD and SET outputs with the previous native editor."""
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
AREA = REPO/"research/production-cli-parity/add-rpath-composition/role-transfer"
ORIG = AREA/"common-index/public/normal-native-b606a959d/installed.json.gz"
SHA = "fcecbbb90c6d4bfa78cd845ff32135946fcaf1134fa868054aee15e349e42fd8"

def digest(file):
    with file.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def run(candidate):
    api = runpy.run_path(str(AREA/"replay.py"))
    sources = json.load(gzip.open(ORIG))
    env = {k:v for k,v in os.environ.items() if not k.startswith("LD_") and k!="PATCHELF_DEBUG"}
    with TemporaryDirectory(prefix="patchelf-installed-rebase-") as tmp:
        stage = Path(tmp)
        prior = stage/"older"
        archive = Path.home()/".cache/patchelf-research/verified-native"/SHA/"patchelf.zst"
        subprocess.run(["zstd","-dq",archive,"-o",prior],check=True)
        prior.chmod(0o700)
        assert digest(prior)==SHA
        def one(pair):
            i, entry = pair
            src = Path(entry["path"])
            assert digest(src)==entry["original"]
            before = api["observe"](src)
            assert json.loads(json.dumps(before))==entry["roles"]
            result = {"source":str(src),"sha":entry["original"]}
            for flag,arg in [("add",entry["component"]),("set",entry["actualSetArg"])]:
                outcomes=[]
                for editor in (prior,candidate):
                    dst=stage/f"{i}-{flag}"
                    dst.write_bytes(b"untouched")
                    dst.chmod(0o640)
                    st=dst.stat()
                    proc=subprocess.run([editor,"--"+flag+"-rpath",arg,"--output",dst,src],env=env,capture_output=True)
                    outcome={"status":proc.returncode,"stdout":proc.stdout.hex(),"stderr":proc.stderr.decode(),"sha":digest(dst)}
                    if proc.returncode:
                        assert dst.read_bytes()==b"untouched" and dst.stat().st_mode==st.st_mode and dst.stat().st_mtime_ns==st.st_mtime_ns
                    else:
                        roles=api["observe"](dst)
                        for k in ("linked","loaded"):
                            retained=lambda view: [x for x in view[k] if x[0] in ("NEEDED","SONAME")]
                            assert retained(roles)==retained(before)
                            assert ("RUNPATH",api["components"](before[k],entry["component"])) in roles[k], (k,src)
                    assert digest(src)==entry["original"]
                    outcomes.append(outcome)
                    dst.unlink()
                assert outcomes[0]==outcomes[1],(src,flag,outcomes)
                result[flag]=outcomes[1]
            return result
        with ThreadPoolExecutor(2) as pool:
            rows=list(pool.map(one,enumerate(sources)))
    return {"originals":len(rows),"candidate":digest(candidate),"previous":SHA,"edits":rows}



def relocated_calls(candidate, result):
    rows=result["edits"]
    interpreter=Path(rows[14]["source"])
    assert interpreter.name=="ld-linux-aarch64.so.1"
    env={k:v for k,v in os.environ.items() if not k.startswith("LD_")}
    program="""import ctypes as c,sys
library=c.CDLL(sys.argv[1])
func=getattr(library,sys.argv[2])
func.restype=c.c_char_p if sys.argv[3]=="text" else c.c_int
value=func()
print(value.decode() if isinstance(value,bytes) else value)
"""
    calls=[]
    with TemporaryDirectory(prefix="patchelf-relocated-api-") as temp:
        for index,fn,kind in [(17,"sqlite3_libversion_number","int"),(37,"zlibVersion","text")]:
            entry=rows[index]
            src=Path(entry["source"])
            assert digest(src)==entry["sha"]
            folder=Path(temp)/str(index)
            folder.mkdir()
            for f in src.parent.iterdir():
                if ".so" in f.name and f.name!=src.name:
                    (folder/f.name).symlink_to(f)
            dest=folder/src.name
            prefix=[]
            if index==17:
                path=subprocess.check_output([candidate,"--print-rpath",src],env=env,text=True).rstrip("\n")
                prefix=[interpreter,"--library-path",":".join([path,str(interpreter.parent),"/lib/aarch64-linux-gnu","/usr/lib/aarch64-linux-gnu"])]
            def call():
                return subprocess.check_output([*prefix,sys.executable,"-IS","-c",program,dest,fn,kind],env=env,timeout=15,text=True).strip()
            shutil.copyfile(src,dest)
            expected=call()
            subprocess.run([candidate,"--add-rpath","$ORIGIN/../lib","--output",dest,src],check=True,env=env)
            assert digest(dest)==entry["add"]["sha"] and call()==expected
            calls.append({"original":str(src),"operation":"--add-rpath $ORIGIN/../lib","function":fn,"result":expected,"after":digest(dest)})
    return calls

if __name__=="__main__":
    result=run(Path(sys.argv[1]).resolve())
    result["relocated_calls"]=relocated_calls(Path(sys.argv[1]).resolve(),result)
    Path(sys.argv[2]).write_bytes(gzip.compress(json.dumps(result,sort_keys=True,indent=1).encode(),mtime=0))
    print({k:sum(r[k]["status"]==0 for r in result["edits"]) for k in ("add","set")})
