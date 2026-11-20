"""Make GNU-linked definition chains, and validate every ordered name and parent."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--out",type=Path,required=True)
parser.add_argument("--cc",default="cc")
args=parser.parse_args()
args.out.mkdir(parents=True,exist_ok=False)
out=args.out.resolve()
(out/"fixture.c").write_text("int example(void) { return 42; }\n")
result={}
for count in (1,128,1024):
    name=f"chain-{count}.so"
    labels=[f"NODE_{i:04d}" for i in range(count)]
    script=[labels[0]+" { global: example; local: *; };"]+[lab+" { } "+parent+";" for lab,parent in zip(labels[1:],labels)]
    (out/"versions.map").write_text("\n".join(script)+"\n")
    cmd=[args.cc,"-shared","-fPIC","-nostdlib","-Wl,-soname,"+name,"-Wl,--version-script=versions.map",
         "-Wl,-rpath,/nix/store/"+"0"*32+"-versioned-runpath/lib","fixture.c","-o",name]
    subprocess.run(cmd,cwd=out,check=True)
    body=(out/name).read_bytes()
    h=struct.unpack_from("<16sHHIQQQIHHHHHH",body)
    sh=[struct.unpack_from("<IIQQQQIIQQ",body,h[6]+h[11]*i) for i in range(h[12])]
    defs,=[s for s in sh if s[1]==0x6ffffffd]; st=sh[defs[6]]; pool=body[st[4]:st[4]+st[5]]
    pos=defs[4]; nodes=[]
    for i in range(defs[7]):
        _,_,_,n,_,first,nxt=struct.unpack_from("<HHHHIII",body,pos)
        aux=pos+first; names=[]
        for j in range(n):
            idx,step=struct.unpack_from("<II",body,aux)
            names.append(pool[idx:pool.index(0,idx)].decode("ascii"))
            aux+=step
        nodes.append(names)
        pos+=nxt
    expected=[[name],[labels[0]]]+[[lab,parent] for lab,parent in zip(labels[1:],labels)]
    assert nodes==expected
    result[name]={"version_nodes":len(nodes),"ordered_occurrences":sum(map(len,nodes)),
                  "sha256":hashlib.sha256(body).hexdigest(),"bytes":len(body),"cc":cmd}
(out/"fixtures.json").write_text(json.dumps(result,indent=2)+"\n")
