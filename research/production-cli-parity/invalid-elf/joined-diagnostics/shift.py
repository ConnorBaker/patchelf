"""Vary source geometry, an existing debug record, and earlier requested operations."""
from pathlib import Path
import json, hashlib, struct, subprocess, sys
src, old, new, oracle, out = map(Path,sys.argv[1:])
out.mkdir()
data=src.read_bytes()
shoff=struct.unpack_from("<Q",data,40)[0]
stride,count=struct.unpack_from("<HH",data,58)
i,= [i for i in range(count) if struct.unpack_from("<I",data,shoff+i*stride+4)[0]==6]
header=shoff+i*stride
start,size=struct.unpack_from("<QQ",data,header+24)
rows=[struct.unpack_from("<Q",data,x)[0] for x in range(start,start+size,16)]
assert len(rows)*16==size and 0 not in rows and 21 not in rows
sources={}
for case in ("original","debug-present","fractional","unaligned"):
    b=bytearray(data)
    if case=="debug-present":struct.pack_into("<Q",b,start,21)
    if case=="fractional":struct.pack_into("<Q",b,header+32,size-1)
    if case=="unaligned":struct.pack_into("<Q",b,header+24,start+1)
    f=out/case;f.write_bytes(b);sources[case]=f
cases={}
for case,f in sources.items():
    opts={"debug":["--add-debug-tag"],"print-then-debug":["--print-needed","--add-debug-tag"],
          "path-then-debug":["--set-rpath","/x","--add-debug-tag"]}
    for action,argv in opts.items():
        for kind,tool in (("parent",old),("joined",new),("upstream",oracle)):
            dest=out/(case+"-"+action+"-"+kind)
            dest.write_bytes(b"preexisting destination\n")
            result=subprocess.run([tool,*argv,"--output",dest,f],capture_output=True,timeout=30)
            text=result.stderr.decode(errors="backslashreplace")
            if kind=="joined":
                assert ("upstream DT_DEBUG insertion diagnostic" in text)==(case=="original" and action=="debug"), (case,action,text)
            cases[case+"/"+action+"/"+kind]={"exit":result.returncode,"stdout":result.stdout.hex(),"stderr":text,
                "destination_unchanged":dest.read_bytes()==b"preexisting destination\n"}
(out/"result.json").write_text(json.dumps(cases,indent=2)+"\n")
