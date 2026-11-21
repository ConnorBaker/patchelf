"""Run both existing editors on disposable copies of the same installed Bash."""
import hashlib
import json
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from installed_bash import ORIGINAL, NEW, dynamic, guest, paths

source = Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash")
cache = Path.home()/".cache/patchelf-research"
lean = "31a06eaba9c809edcdd3d1b6ccae825c9aaf3f2d1a565a1944451e56535dbcf1"
cpp = cache/"retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf"

def sha(b):
    return hashlib.sha256(b).hexdigest()

def observe(b, old):
    rows, pool = dynamic(b)
    def visible(rs):
        return rs[:next(i for i,r in enumerate(rs) if r[1]==0)]
    rs = visible(rows)
    phoff, = struct.unpack_from("<Q", b,32)
    stride, count = struct.unpack_from("<HH", b,54)
    segs = [struct.unpack_from("<IIQQQQQQ",b,phoff+i*stride) for i in range(count)]
    rt, = [s for s in segs if s[0]==2]
    rr = visible([(i,*struct.unpack_from("<qQ",b,i)) for i in range(rt[2],rt[2]+rt[5],16)])
    st, = [r[2] for r in rr if r[1]==5]
    load, = [s for s in segs if s[0]==1 and s[3]<=st<s[3]+s[5]]
    rp = load[2]+st-load[3]
    def meaning(rs,p):
        def value(t,v):
            if t in (1,14,15,29):
                return b[p+v:b.index(0,p+v)].decode()
            return v
        return [(t,value(t,v)) for _,t,v in rs]
    a,r = meaning(rs,pool),meaning(rr,rp)
    assert a==r
    interp, = [s for s in segs if s[0]==3]
    key=Path(old).parent.name[:32].encode()
    return dict(size=len(b),sha=sha(b),paths=paths(b),path_ordinals=[i for i,(t,v) in enumerate(a) if t in (15,29)],
                nonpath=[(t,v) for t,v in a if t not in (15,29)], old_exact=b.count(old.encode()+b'\0'),
                old_libdir=b.count(old.encode()),store_key=b.count(key),new_exact=b.count(NEW.encode()+b'\0'),
                store_keys=sorted({key.decode() for key in re.findall(rb"/nix/store/([0-9abcdfghijklmnpqrsvwxyz]{32})-",b)}),
                interpreter=b[interp[2]:interp[2]+interp[5]].rstrip(b'\0').decode())

def run(editor, root):
    b=source.read_bytes()
    assert sha(b)==ORIGINAL
    (_,old),=paths(b)
    raw=bytearray(b)
    rows,_=dynamic(b)
    j=next(i for i,r in enumerate(rows) if r[1]==0)
    assert rows[j+1][1]==0
    index=next(v for _,k,v in rows if k==29)
    struct.pack_into("<qQ",raw,rows[j][0],29,index)
    first=root/"duplicate"; first.write_bytes(raw)
    result={}
    files={"duplicate":first}
    definition=[("set","duplicate",["--set-rpath",NEW]),("force","set",["--force-rpath","--set-rpath",NEW]),
                ("removed","set",["--remove-rpath"]),("normalized","removed",["--force-rpath","--set-rpath",NEW]),
                ("force_again","normalized",["--force-rpath","--set-rpath",NEW]),
                ("removed_again","normalized",["--remove-rpath"]),("normalized_again","removed_again",["--force-rpath","--set-rpath",NEW])]
    result["duplicate"]=observe(raw,old)
    for label,prev,flags in definition:
        if prev not in files: continue
        target=root/label
        p=subprocess.run([editor,*flags,"--output",target,files[prev]],capture_output=True)
        if p.returncode:
            result[label]={"error":p.stderr.decode().strip(),"status":p.returncode}; continue
        files[label]=target; result[label]=observe(target.read_bytes(),old)
    for label,f in files.items():
        pkg=root/("pkg-"+label)
        (pkg/"bin").mkdir(parents=True); (pkg/"lib").mkdir()
        for name in ("libdl.so.2","libc.so.6"): shutil.copyfile(Path(old)/name,pkg/"lib"/name)
        exe=pkg/"bin/bash"; shutil.copyfile(f,exe); exe.chmod(0o755)
        result[label]["before"]=guest(exe)
        moved=root/("moved-"+label); pkg.rename(moved)
        result[label]["after"]=guest(moved/"bin/bash")
        nar = subprocess.check_output(["nix-store","--dump",moved/"bin/bash"])
        key = Path(old).parent.name[:32].encode()
        result[label]["nar_old_key_count"]=nar.count(key)
    for label in ("duplicate","set","force","removed","normalized","force_again","removed_again","normalized_again"):
        r=result[label]
        assert r["before"]==r["after"] and r["after"]["version"]=="5.3.20(1)-release"
        wanted=label in ("set","normalized","force_again","normalized_again")
        assert all(v==wanted for v in r["after"]["local_providers"].values())
        assert r["nar_old_key_count"]==r["store_key"]==2 and r["old_exact"]==1
        assert r["interpreter"]==result["duplicate"]["interpreter"] and r["store_keys"]==result["duplicate"]["store_keys"]
        assert [t for t,v in r["nonpath"]]==[t for t,v in result["duplicate"]["nonpath"]]
        assert [v for t,v in r["nonpath"] if t==1]==[v for t,v in result["duplicate"]["nonpath"] if t==1]
    assert result["force"]["paths"]==[[29,old],[15,NEW]] and result["removed"]["paths"]==[]
    assert result["normalized"]["paths"]==result["normalized_again"]["paths"]==[[15,NEW]]
    assert result["normalized"]["sha"]==result["force_again"]["sha"]
    if sha(editor.read_bytes())==lean:
        assert result["normalized"]["sha"]==result["normalized_again"]["sha"]
    else:
        assert result["normalized"]["size"]<result["normalized_again"]["size"]
    assert source.read_bytes()==b and first.read_bytes()==raw
    return result

if __name__=="__main__":
    with TemporaryDirectory() as d:
        root=Path(d); binary=root/"editor"
        subprocess.run(["zstd","-qd","-o",binary,cache/"verified-native"/lean/"patchelf.zst"],check=True)
        binary.chmod(0o755); assert sha(binary.read_bytes())==lean
        results={}
        for editor in [cpp,binary]:
            k=sha(editor.read_bytes()); tmp=root/k; tmp.mkdir()
            results[k]=run(editor,tmp)
        print(json.dumps(results,indent=2))
