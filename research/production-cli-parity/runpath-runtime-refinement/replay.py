"""Reopen actual command outputs and compare each research observer on each file."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import struct

arg=argparse.ArgumentParser(description=__doc__)
for key in ("lean","upstream","lake","mathlib","imports","no-spare","out"):
    arg.add_argument("--"+key,type=Path,required=True)
arg.add_argument("--apt",type=Path,default=Path("/usr/bin/apt"))
arg.add_argument("--bluetooth-sendto",type=Path,default=Path("/usr/bin/bluetooth-sendto"))
arg.add_argument("--libbluetooth",type=Path,default=Path("/usr/lib/aarch64-linux-gnu/libbluetooth.so.3"))
arg.add_argument("--libz",type=Path,default=Path("/usr/lib/aarch64-linux-gnu/libz.so.1"))
arg.add_argument("--verify-record",action="store_true",help="Verify the pinned historical binaries and controls")
a=arg.parse_args()
root=a.out.resolve();root.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
read=lambda name:json.loads(gzip.decompress((here/(name+".json.gz")).read_bytes()))
sha=lambda data:hashlib.sha256(data).hexdigest()
edits=read("source-edits")
expected=read("outcomes");views=read("observations")
tools={"lean":a.lean.resolve(),"upstream":a.upstream.resolve()}
if a.verify_record:
    assert {k:sha(v.read_bytes()) for k,v in tools.items()} == read("native-relocation")["executables"]
helpers=here.parent.parent/"dynamic-path-window/insertion/placement/comparison/package-version-requirements/replay.py"
spec=importlib.util.spec_from_file_location("gnu_controls",helpers)
gen=importlib.util.module_from_spec(spec);spec.loader.exec_module(gen)
files=[];report={}
for case,config in edits.items():
    base=config["base"]
    data=bytearray(getattr(a,base.replace("-","_")).read_bytes())
    assert sha(data)==edits[base]["source"]
    if case=="split-gnu":data=gen.split(gen.variant(data,"aux",3707))
    elif case=="divergent-gnu":
        data=bytearray(gen.split(data))
        _,fields,origin,_=gen.reference(data)
        index,=struct.unpack_from("<I",data,fields["aux"])
        assert data[origin+index:origin+index+11]==b"GLIBC_2.34\0"
        data[origin+index+9]=ord("5")
    else:
        for index,value in config["patch"]:data[index]=value
    assert sha(data)==config["source"]
    dest=root/case;dest.mkdir()
    src=dest/"source";src.write_bytes(data);files.append(src)
    report[case]={"request":config["request"],"source":sha(data),"writers":{}}
    for label,exe in tools.items():
        results=[];mid=dest/(label+".middle");end=dest/(label+".removed")
        for flags,inp,out in [(["--set-rpath",config["request"]],src,mid),(["--remove-rpath"],mid,end)]:
            if not inp.exists():break
            run=subprocess.run([exe,*flags,"--output",out,inp],capture_output=True)
            item={"argv":flags,"exit":run.returncode,"stderr":run.stderr.decode(),"out":None}
            if run.returncode==0:
                item["out"]=sha(out.read_bytes());files.append(out)
            else:assert not out.exists()
            results.append(item)
        report[case]["writers"][label]=results
        if a.verify_record:assert results==expected[case]["writers"][label],(case,label)
        assert sha(src.read_bytes())==config["source"]
env={k:os.environ[k] for k in ("PATH","HOME","LANG","LC_ALL","TMPDIR") if k in os.environ}
env["LEAN_PATH"]=str(a.imports.resolve())
run=subprocess.run([a.lake.resolve(),"env","lean","-DwarningAsError=true","--run",here/"RegisteredReads.lean",*files],
                   cwd=a.mathlib,env=env,capture_output=True,text=True,check=True)
actual={}
for line in run.stdout.splitlines():
    record=json.loads(line);p=Path(record["file"]);case=p.parent.name
    actual.setdefault(case,{})[p.name]=record["reads"]
    if a.verify_record:assert record["reads"]==views[case][p.name],(case,p.name)
assert sum(map(len,actual.values()))==len(files)
for case,group in actual.items():
    src=group["source"]
    for file,view in group.items():
        if file=="source":continue
        paths=[[29,list(edits[case]["request"].encode())]] if file.endswith(".middle") else []
        path_ok="ok" in view["paths"] and view["paths"]["ok"]==[paths,src["paths"]["ok"][1]]
        outcomes={k:("source refusal" if "error" in src[k] else "target refusal" if "error" in v else
                     "same" if v==src[k] else "changed") for k,v in view.items() if k!="paths"}
        report[case].setdefault("comparison",{})[file]={"requested_path_and_retained":path_ok,**outcomes}
        if a.verify_record:
            writer,phase=file.split(".")
            assert path_ok and outcomes==expected[case]["retained"][writer][phase]
(root/"report.json").write_text(json.dumps(report,indent=2)+"\n")
(root/"observations.json.gz").write_bytes(gzip.compress(json.dumps(actual,sort_keys=True).encode(),mtime=0))
print(f"{len(actual)} fixture/request combinations, {len(files)} source and reopened output files")
