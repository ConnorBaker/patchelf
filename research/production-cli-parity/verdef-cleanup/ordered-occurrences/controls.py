"""Discriminate the original and ordered VERDEF readers through their own public caller and CLI."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

def sha(data):
    return hashlib.sha256(data).hexdigest()


def variants(folder, ordinary, natural, parent):
    shape = parent.read_bytes()
    h = struct.unpack_from("<16sHHIQQQIHHHHHH",shape)
    sh = [struct.unpack_from("<IIQQQQIIQQ",shape,h[6]+h[11]*i) for i in range(h[12])]
    ix, = [i for i,r in enumerate(sh) if r[1]==0x6ffffffd]
    defs = sh[ix]
    pool = sh[defs[6]]
    dyn, = [r for r in sh if r[1]==6]
    path, = [v for k,v in struct.iter_unpack("<QQ",shape[dyn[4]:dyn[4]+dyn[5]]) if k==29]
    start = defs[4]
    pos = start
    parents = []
    aux_rows = []
    for i in range(defs[7]):
        ver,flags,index,n,hashed,first,nxt = struct.unpack_from("<HHHHIII",shape,pos)
        aux = pos+first
        for j in range(n):
            offset,step = struct.unpack_from("<II",shape,aux)
            if j > 0:
                parents.append((i,j,aux))
            aux_rows.append(aux)
            aux += step
        if nxt:
            pos += nxt
    _,_,field = parents[0]
    path_text = shape[pool[4]+path:shape.index(0,pool[4]+path)]
    assert path_text.endswith(b"/lib") and shape[pool[4]+pool[5]-1] == 0
    def patch(*changes):
        buf=bytearray(shape)
        for off,fmt,value in changes:
            struct.pack_into(fmt,buf,off,value)
        return bytes(buf)
    cases = {"ordinary":ordinary.read_bytes(),"natural":natural.read_bytes(),"parent":shape,
             "parent-only-suffix":patch((field,"<I",path+len(path_text)-3)),
             "early-name-and-late-bad-next":patch((aux_rows[0],"<I",pool[5]),(pos+16,"<I",4)),
             "short-aux":patch((h[6]+ix*h[11]+32,"<Q",field-start+4)),
             "no-final-nul":patch((field,"<I",pool[5]-1),(pool[4]+pool[5]-1,"<B",0x78)),
             "nonzero-empty":patch((field,"<I",pool[5]-1)),
             "truncated-file":shape[:field+4]}
    sources={}
    for name,body in cases.items():
        p=folder/(name+".so");p.write_bytes(body); sources[name]=p
    return sources


def observe(lean, project, proof, paths):
    mod = Path(__file__).with_name("Observe.lean").resolve()
    charenv={k:os.environ[k] for k in ("PATH","HOME","TMPDIR") if k in os.environ}
    charenv.update(LC_ALL="C",LEAN_PATH=os.pathsep.join(map(str,[proof,project/".lake/build/lib/lean",project/".lake/packages/Cli/.lake/build/lib/lean"])))
    got=subprocess.run([lean,"-DwarningAsError=true","-DmaxHeartbeats=200000","--run",mod,*paths],env=charenv,check=True,text=True,capture_output=True)
    assert not got.stderr
    values={}
    for line in got.stdout.splitlines():
        tag,*xs=line.split("\t")
        if tag=="file":
            d={"ordered_names":[]};values[Path(xs[0]).name]=d
        elif tag=="name":
            d["ordered_names"].append([int(xs[0]),bytes(ast.literal_eval(xs[1])).hex()])
        elif tag=="table":
            d.update(section=int(xs[0]),rows_sha256=sha(bytes(ast.literal_eval(xs[1]))))
        elif tag in ("reader-error","declined","qualified"):
            d[tag]=xs[0]
        else:
            raise ValueError(line)
    return values


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ["ordinary","natural","parent","lean","old-project","new-project","old-proof","new-proof","old-cli","new-cli","out"]:
        p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
    sources=variants(out,a.ordinary,a.natural,a.parent)
    source_hashes={k:sha(f.read_bytes()) for k,f in sources.items()}
    batches={}
    for role,project,proof,cli in [("original",a.old_project,a.old_proof,a.old_cli),("candidate",a.new_project,a.new_proof,a.new_cli)]:
        dests=[];runs={};fold=out/role;fold.mkdir()
        for name,source in sources.items():
            dst=fold/source.name
            cmd=[cli,"--set-rpath","/new","--output",dst,source]
            run=subprocess.run(cmd,text=True,capture_output=True)
            runs[name]={"exit":run.returncode,"stderr":run.stderr,"output_sha256":sha(dst.read_bytes()) if dst.exists() else None}
            if run.returncode==0:dests.append(dst)
        old=observe(a.lean,project,proof,sources.values());new=observe(a.lean,project,proof,dests)
        batches[role]={"binary_sha256":sha(cli.read_bytes()),"sources":old,"emitted":new,"commands":runs}
    original,candidate=batches.values()
    def errors(d):return {k:v for k,v in d.items() if k not in ("reader-error","declined")}
    for name,file in sources.items():
        a0,a1=[b["sources"][file.name] for b in batches.values()]
        assert errors(a0)==errors(a1),name
        if name in ("ordinary","parent","natural","parent-only-suffix","nonzero-empty"):assert "reader-error" not in a0
        else:assert "reader-error" in a0 and "reader-error" in a1
        if name in ("ordinary","parent"):assert a0.get("qualified")=="yes"
        if name in ("natural","parent-only-suffix"):assert "declined" in a0
        assert original["commands"][name]["exit"]==candidate["commands"][name]["exit"]
        assert original["commands"][name]["output_sha256"]==candidate["commands"][name]["output_sha256"]
        if file.name in original["emitted"]:
            assert errors(original["emitted"][file.name])==errors(candidate["emitted"][file.name])
    assert {k:sha(f.read_bytes()) for k,f in sources.items()}==source_hashes
    result={"input_sha256":source_hashes,"observations":batches}
    (out/"results.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__=="__main__":
    main()
