"""Use an authenticated 4.29 parent or the existing complete window-reader tier."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent
PACKAGE = SOURCE.parent
KEY = "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3"
sys.path.insert(0,str(SOURCE))
sys.dont_write_bytecode = True
import replay as historical
import reader


def sha(b):
    return hashlib.sha256(b).hexdigest()


def run(w, sdk, old, live, bench):
    prior = json.loads((SOURCE/"verified.json").read_bytes())["build"]["recompiled"]
    deeper = json.loads((SOURCE/"reader.json").read_bytes())["new"]
    parent = json.load(gzip.open(PACKAGE.parents[1]/"ordinary-source/parent-vm.json.gz"))["facets"]
    if old:
        normal,_,_=historical.graph(w,old,sdk/"lean")
        extra=w/"historical"
        extra.mkdir()
        encoded=json.load(gzip.open(SOURCE.parents[2]/"ordinary-source/validator-source.json.gz"))
        (extra/"NoteMemoryView.lean").write_text(encoded["NoteMemoryView"])
        shutil.copyfile(reader.HEADER,extra/"HeaderByte.lean")
        live=[extra,normal,old]
        for n in reader.NAMES:
            if n not in ("HeaderByte","NoteMemoryView"):
                shutil.copyfile(SOURCE/(n+".lean"),extra/(n+".lean"))
            sp.run([sdk/"lean","-DwarningAsError=true","-o",n+".olean",n+".lean"],cwd=extra,check=True,
                   env=os.environ|{"LEAN_PATH":os.pathsep.join(map(str,live))})
    refs={n:r[".olean"] for n,r in parent.items()}
    refs.update({n:r["facets"][".olean"] for n,r in prior.items()})
    refs.update({n:r["olean"] for n,r in deeper.items()})
    # Transaction is an independent entry; no proof, comparison or command here imports it.
    for n,expected in refs.items():
        if n == "Transaction": continue
        rel=n.replace(".","/")+".olean"
        hit=next(p/rel for p in live if (p/rel).exists())
        assert sha(hit.read_bytes())==expected,n
    env=os.environ|{"LEAN_PATH":os.pathsep.join(map(str,[w,*live])), "PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
    for n in ("Within","Caller","Public","Parity","Cmd"):
        shutil.copyfile(HERE/(n+".lean"),w/(n+".lean"))
        sp.run([sdk/"lean","-DwarningAsError=true","-o",n+".olean",n+".lean"],cwd=w,env=env,check=True)
    sp.run([sdk/"leanchecker","Public","Parity","Cmd"],cwd=w,env=env,check=True)
    cases=w/"cases";cases.mkdir()
    windows=json.loads((PACKAGE/"windows.json").read_bytes())
    origin=json.loads((SOURCE/"verified.json").read_bytes())["controls"]
    for stem in ("overlap","separated"):
        data=bytearray(Path(windows[stem+"-115"]["registered"]).read_bytes())
        assert sha(data)==origin[stem+"-template"]["sha256"] and data[65320]==1
        data[65320]=13
        assert sha(data)==origin[stem+"-template"]["original"]
        (cases/(stem+".so")).write_bytes(data)
    data[482]=51
    (cases/"header.so").write_bytes(data)
    direct=sp.check_output([sdk/"lean","-DwarningAsError=true",HERE/"Observe.lean"],cwd=w,env=env,text=True)
    assert direct==(HERE/"ordinary.txt").read_text()
    for name,h in json.loads((HERE/"outputs.json").read_text()).items():
        assert sha((w/name).read_bytes())==h,name
    # The new option is supplied to the ordinary runFlags entry by the same driver as the prior experiment.
    dest=w/"direct-output"
    for stem,mask,want in [("separated",191,0),("overlap",191,1)]:
        dest.write_bytes(b"previous")
        rc=sp.run([sdk/"lean","--run","Cmd.lean","fallback",cases/(stem+".so"),dest,"$ORIGIN/new",KEY,"482",str(mask)],cwd=w,env=env)
        assert rc.returncode==want and dest.read_bytes()==(w/f"{stem}-482-{mask}.out").read_bytes()
    if bench:
        sp.run([sdk/"lean","-DwarningAsError=true",HERE/"Bench.lean"],cwd=w,env=env,check=True)
    print("12 source and ordinary comparisons, two literal entry runs and three kernel roots passed.")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("sdk_bin",type=Path)
    opts=ap.add_mutually_exclusive_group(required=True)
    opts.add_argument("--base",type=Path);opts.add_argument("--window-tier",nargs="+",type=Path)
    ap.add_argument("--bench",action="store_true")
    args=ap.parse_args()
    with TemporaryDirectory(prefix="licensed-choice-") as d:
        run(Path(d),args.sdk_bin.resolve(),args.base and args.base.resolve(),
            [p.resolve() for p in args.window_tier or []],args.bench)
