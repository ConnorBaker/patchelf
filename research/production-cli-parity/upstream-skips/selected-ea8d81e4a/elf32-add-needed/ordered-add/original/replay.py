"""Check a 42bf normal donor and replay the 11d ordinary original→file theorem."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
lower, sdk = (Path(v).resolve() for v in sys.argv[1:3])
profile = Path(sys.argv[3]).resolve() if len(sys.argv)>3 else here
repo = Path(sp.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
def git(pin, path):
    return sp.check_output(["git", "-C", repo, "show", pin+":"+str(path)])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def ledger(name):
    return json.loads(gzip.decompress((here/name).read_bytes()))
base = ledger("base.gz")
final = json.loads(gzip.decompress((profile/"public.gz").read_bytes()))
pin = "11d85f865f81cc7cbb2b3377513b25ba5449b25e"
if profile != here:
    pin = (profile/"product-pin").read_text().strip()
with tempfile.TemporaryDirectory(prefix="original-add-") as tmp:
    t = Path(tmp)
    prod, upper = t/"product", t/"upper"
    upper.mkdir()
    os.environ.update(PATH=str(sdk)+os.pathsep+os.environ["PATH"], LEAN_PATH=str(upper)+os.pathsep+str(prod))
    for n, row in base.items():
        p = Path(*n.split("."))
        for e, h in row["facets"].items():
            src = lower/p.with_suffix(e)
            assert sha(src)==h, (n,e)
            dst = prod/p.with_suffix(e)
            dst.parent.mkdir(exist_ok=True, parents=True)
            try:
                os.link(src.resolve(), dst)
            except OSError:
                shutil.copyfile(src, dst)
        assert all(base[k]["artifact"]==h for k,h in row["deps"].items())
    (t/"version").write_bytes(git(pin, "version"))
    (t/"sources.py").write_bytes(git("2fdd9b709","research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-c326/sources.py"))
    sp.run([sys.executable,t/"sources.py",repo,t],check=True)
    done = set()
    def build(n):
        if n in done: return
        row = final[n]
        for k in row["direct"]: build(k)
        p = Path(*n.split("."))
        project = n.startswith(("Patchelf.","Cli."))
        d = prod if project else upper
        src = d/p.with_suffix(".lean")
        if not project or n not in base or base[n]["artifact"] != row["facets"][".olean"] or sha(src)!=row["source"]:
            for e in (".lean",".olean",".olean.private",".olean.server",".ir"):
                (d/p.with_suffix(e)).unlink(missing_ok=True)
            if project:
                src.write_bytes(git(pin,Path("lean")/p.with_suffix(".lean")))
            else:
                choices = [profile/src.name,here/src.name,here.parent/"source-retention"/src.name,t/"joined"/src.name]
                shutil.copyfile(next(v for v in choices if v.exists() and sha(v)==row["source"]),src)
            assert sha(src)==row["source"], n
            sp.run([sdk/"lean","-DwarningAsError=true","-o",p.with_suffix(".olean"),p.with_suffix(".lean")],cwd=d,check=True)
        assert sha(src)==row["source"], n
        for e,h in row["facets"].items(): assert sha(d/p.with_suffix(e))==h,(n,e)
        done.add(n)
    build("UsefulAdd");build("Patchelf.Main")
    for n in ["UsefulAdd","NoSpare","Patchelf.Elf.OrderedAdd","Patchelf.Main"]:
        sp.run([sdk/"leanchecker",n],cwd=upper,check=True)
    sp.run([sys.executable,here/"roster.py",sdk,t/"audit.gz","Patchelf.Main","UsefulAdd"],check=True)
    assert json.loads(gzip.decompress((t/"audit.gz").read_bytes()))==final
    inputs=t/"inputs";inputs.mkdir()
    with tarfile.open(here.parent.parent/"fixtures.tar.gz") as tar:
        for n in ["ordinary","large","libfoo.so","libbar.so"]:
            (inputs/n).write_bytes(tar.extractfile("lld/"+n).read())
    for n in ["place","compact","controls","watch_nobits","bounds"]:
        shutil.copyfile(here.parent/(n+".py"),t/(n+".py"))
        sp.run([sys.executable,t/(n+".py")],cwd=t,check=True)
    (t/"data").mkdir()
    shutil.copyfile(inputs/"ordinary",t/"data/ordinary")
    sp.run([sys.executable,here/"short.py"],cwd=t,check=True)
    for n in ["below","equal"]: shutil.copyfile(t/"data"/n,t/n)
    output=sp.check_output([sdk/"lean","-DwarningAsError=true",here/"FinalCases.lean"],cwd=t,text=True)
    assert output==(here/"cases.log").read_text(),output
    print(output,end="")
    if profile != here:
        sp.run([sys.executable,profile/"controls.py",repo,t,sdk,sys.argv[4]],check=True)
