"""Replay the deployed and strengthened checks, the ADD commands and the process observations."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
SOURCE=runpy.run_path(str(HERE.parent/"replay.py"))
REPO=Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True,cwd=HERE).strip())
SDK=Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin"
ORACLE=json.loads((HERE.parent/"extended.json").read_text())["dynamic_file_size"]
def sha(b):return hashlib.sha256(b).hexdigest()
def controls(d,base,trial,sdk,fixture):
    if fixture:
        orig=fixture.read_bytes()
        shutil.copy2(fixture.with_name("libpkgdep.so"),d/"libpkgdep.so")
    else:
        g=SOURCE["g"]
        src=next(path for name,entry,hidden,path in g["sources"](d) if (name,entry,hidden)==("client.so",0x3d0,False))
        orig,_=SOURCE["shadow"](src.read_bytes(),g["FIX"]["sections"],"nobits",header="file")
    assert sha(orig)=="d02c7044b0f4dcce785c322bbae68bb648d704803225d3cb67ab9b951d99c976"
    move=SOURCE["move"]
    (d/"Main.lean").write_text("import Patchelf.Main\n")
    def cmd(lib,file,*args):
        return subprocess.run([sdk/"lean","--run",file,*args],cwd=d,env={"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(lib)},capture_output=True,text=True)
    def add(lib,path,component,target):
        target.write_bytes(b"sentinel");target.chmod(0o640);before=target.stat()
        r=cmd(lib,"Main.lean","--add-rpath",component,"--output",target.name,path.name)
        if r.returncode:
            st=target.stat();assert target.read_bytes()==b"sentinel" and st.st_mtime_ns==before.st_mtime_ns and st.st_mode==before.st_mode
        return [r.returncode,r.stderr.strip(),sha(target.read_bytes())]
    first=d/"first";source=d/"original";source.write_bytes(orig)
    assert add(base,source,"x",first)==[0,"","aaa68d50b991b996e13ae2ba7fc0db53fd51bb02bb1301b473f19567b3d135c0"]
    assert add(trial,source,"x",d/"peer")==[0,"",sha(first.read_bytes())]
    watched=d/"watched";watched.write_bytes(move(orig,208))
    result={"watched_first_add":{label:add(lib,watched,"x",d/(label+".first")) for label,lib in [("selected",base),("trial",trial)]}}
    assert all(x[0]==1 for x in result["watched_first_add"].values())
    def validate(lib,src):
        r=cmd(lib,"Main.lean","validate",src.name)
        return [r.returncode,r.stderr.strip()]
    for n in [32,288,544,4128,3072,3073]:
        b=move(first.read_bytes(),208);struct.pack_into("<QQ",b,208,n,n)
        f=d/str(n);f.write_bytes(b);row={"sha256":sha(b),"end":struct.unpack_from("<Q",b,184)[0]+n,"bytes":len(b)}
        for label,lib in [("selected",base),("trial",trial)]:
            r=cmd(lib,HERE/"Inspect.lean",watched.name,f.name)
            if r.returncode:raise RuntimeError(r.stderr+r.stdout)
            v=validate(lib,f);assert v[0]==(5 if label=="trial" and n>3072 else 0)
            row[label]={"validation":v,"readers":r.stdout.splitlines()}
            if n in [32,288,544,4128]:row[label]["second_add"]=add(lib,f,"y",d/"second")
        if str(n) in ORACLE["capacities"]:
            prior=ORACLE["capacities"][str(n)];assert sha(b)==prior["sha256"]
            r=subprocess.run([sys.executable,"-IS",HERE.parents[2]/"live.py",f,"208"],cwd=d,text=True,capture_output=True)
            row["live"]=[r.returncode,r.stdout.strip()];assert row["live"]==prior["process"]
        result[str(n)]=row
    # One well-formed note. Actual ADD must preserve the bytes as file data;
    # a +1 claim is distinguishable without changing any backing notes.
    note=struct.pack("<III",4,4,1)+b"XYZ\0"+bytes.fromhex("78563412")
    for label,kind,off,n,body in [
        ("backed-note",4,len(orig),20,orig+note),("truncated-note",4,len(orig),21,orig+note),
        ("empty-note",4,len(orig)+1,0,orig),("unused",0,len(orig)+1,99999,orig)]:
        b=bytearray(body);start=64+56*3
        struct.pack_into("<I",b,start,kind);struct.pack_into("<QQQQQ",b,start+8,off,0,0,n,n)
        f=d/label;f.write_bytes(b);row={"sha256":sha(b),"source_file_size":len(b),"p_offset":off,"p_filesz":n}
        for mode,lib in [("selected",base),("trial",trial)]:
            target=d/(mode+".note");v=validate(lib,f);a=add(lib,f,"x",target)
            assert v[0]==(5 if label=="truncated-note" and mode=="trial" else 0)
            assert a[0]==(1 if label=="truncated-note" and mode=="trial" else 0)
            row[mode]={"validate":v,"add":a}
            if not a[0]:
                data=target.read_bytes()
                assert struct.unpack_from("<I",data,start)[0]==kind and struct.unpack_from("<Q",data,start+8)[0]==off and struct.unpack_from("<Q",data,start+32)[0]==n
                row[mode]["final_size"]=len(data);row[mode]["final_validate"]=validate(lib,target)
                if n in (20,21):assert data[off:off+20]==note
        result[label]=row
    installed=[Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1"),
               Path.home()/".mamba/envs/handheld/lib/libzstd.so.1"]
    for i,path in enumerate(installed):
        source=d/("installed"+str(i));source.write_bytes(path.read_bytes())
        item={"source_sha256":sha(source.read_bytes()),"component":"$ORIGIN/../lib","name":path.name}
        for label,lib in [("selected",base),("trial",trial)]:
            target=d/("installed-out"+str(i)+label)
            item[label]={"validate":validate(lib,source),"add":add(lib,source,item["component"],target)}
            if item[label]["add"][0]==0:item[label]["final_validate"]=validate(lib,target)
        assert item["selected"]==item["trial"],item
        result[path.name]=item
    return result

def proofs(d,base,trial,sdk):
    old=d/"role";new=d/"law";old.mkdir();new.mkdir()
    admission=REPO/"research/production-cli-parity/runpath-runtime-refinement/aarch64-stored-production/current-removal/composition/original-source/validator-pools/joined-4a/PathPoolAdmission.lean"
    for tier,product,leaves,root in [(old,base,["Extent","PathPoolAdmission","PathCapacity"],"PathCapacity"),
            (new,trial,["Extent","PathPoolAdmission","PathCapacity","WireExtent","AppendExtent"],"AppendExtent")]:
        env={"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(tier)+":"+str(product)}
        for name in leaves:
            shutil.copyfile(admission if name=="PathPoolAdmission" else HERE/(name+".lean"),tier/(name+".lean"))
            subprocess.run([sdk/"lean","-DwarningAsError=true","-o",name+".olean",name+".lean"],env=env,cwd=tier,check=True)
        subprocess.run([sdk/"leanchecker","--fresh",root],env=env,cwd=tier,check=True)
    shutil.copyfile(HERE/"Audit.lean",new/"Audit.lean")
    subprocess.run([sdk/"lean","-DwarningAsError=true","Audit.lean"],env=env,cwd=new,check=True)
    result=runpy.run_path(str(HERE/"bind.py"))["observe"](sdk,base,trial,old,new)
    assert result==json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("prefix",type=Path);ap.add_argument("--sdk",type=Path,default=SDK)
    ap.add_argument("--fixture",type=Path,help="exact terminal-pht-file adjacent to libpkgdep.so, else rebuild GNU fixture")
    ap.add_argument("--prepared",type=Path,help="source and interface-bound peer trial");ap.add_argument("--record",type=Path)
    a=ap.parse_args();base=a.prefix.resolve();sdk=a.sdk.resolve()
    with tempfile.TemporaryDirectory(prefix="elf-file-extent-") as tmp:
        d=Path(tmp);trial=a.prepared.resolve() if a.prepared else d/"trial"
        if not a.prepared:
            trial.mkdir();runpy.run_path(str(HERE/"rebind.py"))["build"](sdk,base,trial,REPO)
        proofs(d,base,trial,sdk)
        result=controls(d,base,trial,sdk,a.fixture)
        s=json.dumps(result,indent=2)+"\n"
        if (HERE/"results.json").exists():assert result==json.loads((HERE/"results.json").read_text())
        if a.record:a.record.write_text(s)
        else:print(s,end="")
if __name__=="__main__":main()
