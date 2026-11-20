"""Exercise the original no-cache qualifier on a real PT_NOTE after a shstrtab-only rename."""
import argparse,hashlib,json,os,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ("lean","production","imports","cached","out"):p.add_argument("--"+k,required=True,type=Path)
p.add_argument("--requester",type=Path,help="Native independently observed Nix requester with renamed section")
p.add_argument("--fixed",type=Path,help="Subsequent runtime-note-aware executable for paired public results")
p.add_argument("--upstream", type=Path, help="Pinned C implementation for cache-retention comparison")
a=p.parse_args()
lean,product,imports,cached,out=(getattr(a,k).resolve() for k in ("lean","production","imports","cached","out"))
out.mkdir(exist_ok=False,parents=True)
oldexe=product/"lean/.lake/build/bin/patchelf"
runner=Path(__file__).resolve().with_name("WitnessRun.lean")
base=cached.read_bytes()
canonical=b".note.nixos.ldcache\0";hidden=b".note.nixos.hidden0\0"
assert base.count(canonical)==1
def sha(b):return hashlib.sha256(b).hexdigest()
def runtime_notes(b):
    assert b[:6]==b"\x7fELF\x02\x01"
    ph=struct.unpack_from("<Q",b,32)[0]
    stride,n=struct.unpack_from("<HH",b,54)
    headers=[struct.unpack_from("<II6Q",b,ph+i*stride) for i in range(n)]
    notes=[]
    for k,_,f,v,pa,size,mem,alignment in headers:
        if k!=4:continue
        assert alignment==4 and any(t==1 and (perm&4) and o<=f and f+size<=o+lim and v==va+f-o for t,perm,o,va,_,lim,_,_ in headers)
        pos=f
        while pos+12<=f+size:
            namesz,descsz,t=struct.unpack_from("<III",b,pos)
            ds=pos+12+((namesz+3)//4)*4
            assert ds+descsz<=f+size
            if t==0x63a86cb6 and b[pos+12:pos+12+namesz]==b"NixOS\0":
                notes.append(dict(offset=pos,address=v+pos-f,descriptor=sha(b[ds:ds+descsz])))
            pos=ds+((descsz+3)//4)*4
    return notes
libs=[imports,product/"lean/.lake/build/lib/lean",product/"lean/.lake/packages/Cli/.lake/build/lib/lean"]
env={"PATH":os.environ["PATH"],"LEAN_PATH":os.pathsep.join(map(str,libs))}
cases=[("canonical-version",base,b"libalpha.so",b"alpha.so"),("hidden-version",base.replace(canonical,hidden),b"libalpha.so",b"alpha.so")]
if a.requester:cases.append(("hidden-Nix-DSO",a.requester.read_bytes(),b"libz.so.1",b"z.so.1"))
report={}
for label,b,old,new in cases:
    w=out/label;w.mkdir();(w/"input.elf").write_bytes(b);(w/"old").write_bytes(old);(w/"new").write_bytes(new)
    stage=subprocess.run([lean,runner],env=env|{"NEEDED_INPUT":"input.elf","NEEDED_OLD":"old","NEEDED_NEW":"new","NEEDED_OUTPUT":"witness"},cwd=w,capture_output=True)
    got=runtime_notes(b);assert len(got)==1
    row=dict(input=sha(b),old=old.hex(),new=new.hex(),source_notes=got,qualifier=stage.returncode)
    policy=subprocess.run([lean,"--run",runner.with_name("CachePolicy.lean"),"input.elf","old","new"],env=env,cwd=w,capture_output=True,check=True).stdout.decode().strip()
    assert policy == ("(some false)" if label=="hidden-Nix-DSO" else "(some true)"), policy
    row["source_policy"]=policy
    for tag,binary in [("original",oldexe),("fixed",a.fixed),("upstream",a.upstream)]:
        if not binary:continue
        answer=w/(tag+".output");answer.write_bytes(b"untouched")
        pub=subprocess.run([binary.resolve(),b"--replace-needed",old,new,b"--output",answer,b"input.elf"],cwd=w,capture_output=True)
        x=answer.read_bytes()
        row[tag]=dict(binary=sha(binary.read_bytes()),exit=pub.returncode,diagnostic=pub.stderr.decode().strip())
        if pub.returncode==0:
            row[tag].update(output=sha(x),notes=runtime_notes(x))
        else:
            assert x==b"untouched"
            row[tag]["unchanged"]=True
        if tag=="fixed":
            assert pub.returncode==0
            assert runtime_notes(x)==(got if label=="hidden-Nix-DSO" else [])
        if tag=="original":
            assert pub.returncode==0 and (len(runtime_notes(x))==0)==(label=="canonical-version")
            assert (stage.returncode==0)==(label=="hidden-version")
            if stage.returncode==0:assert x==(w/"witness").read_bytes()
    report[label]=row
(out/"hidden-notes.json").write_text(json.dumps(report,indent=2)+"\n")
print(out/"hidden-notes.json")
