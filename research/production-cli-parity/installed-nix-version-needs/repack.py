"""Realize the original ordered GNU version requirements with different relative links."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("observations",type=Path,help="ordinary and intervention replay directory")
p.add_argument("output",type=Path)
a=p.parse_args()
a.output.mkdir(exist_ok=False)
suite=json.loads((a.observations/"report.json").read_text())
versions=json.loads((a.observations/"version.json").read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
def demands(buf):
    phoff, = struct.unpack_from("<Q",buf,32)
    step,count = struct.unpack_from("<HH",buf,54)
    phdr = [struct.unpack_from("<II6Q",buf,phoff+i*step) for i in range(count)]
    dyn, = [h for h in phdr if h[0]==2]
    values = {}
    for off in range(dyn[2],dyn[2]+dyn[5],16):
        tag,value = struct.unpack_from("<QQ",buf,off)
        if not tag:
            break
        values[tag] = value
    def file_at(addr,length):
        owner, = [h for h in phdr if h[0]==1 and h[3]<=addr and addr+length<=h[3]+h[5]]
        return owner[2]+addr-owner[3]
    pool_at=file_at(values[5],values[10])
    pool=buf[pool_at:pool_at+values[10]]
    def spelling(index):
        return bytes(pool[index:pool.index(0,index)]).hex()
    head=values[0x6ffffffe]
    total=values[0x6fffffff]
    meanings=[]
    for i in range(total):
        version,n,library,aux,next_head=struct.unpack_from("<HHIII",buf,file_at(head,16))
        cursor=head+aux
        entries=[]
        for j in range(n):
            h,flags,ordinal,title,step=struct.unpack_from("<IHHII",buf,file_at(cursor,16))
            entries.append([h,flags,ordinal,spelling(title)])
            assert (step==0)==(j+1==n)
            cursor+=step
        meanings.append([version,spelling(library),entries])
        assert (next_head==0)==(i+1==total)
        head+=next_head
    return meanings

result={}
for target in ("cli","lib"):
    original=Path(suite["sources"][target]["path"])
    buf=original.read_bytes()
    view=versions[target]["original"]
    start=view["start"]
    groups=[]
    for row in view["roles"]:
        header=struct.unpack_from("<HHIII",buf,start+row["offset"])
        aux=[struct.unpack_from("<IHHII",buf,start+item[0]) for item in row["names"]]
        assert len(aux)==header[1]
        groups.append((header,aux))
    # Lay out each parent followed by its children. The logical parent and
    # child values supply the data; the chosen layout supplies all three links.
    packed=bytearray()
    for i,((version,count,name,_,_),aux) in enumerate(groups):
        stride=16*(1+count)
        packed.extend(struct.pack("<HHIII",version,count,name,16 if count else 0,
                                  stride if i+1<len(groups) else 0))
        for j,(h,flags,ordinal,title,_) in enumerate(aux):
            packed.extend(struct.pack("<IHHII",h,flags,ordinal,title,16 if j+1<count else 0))
    assert len(packed)==view["size"] and packed!=buf[start:start+len(packed)]
    for kind in ("fitting","growing"):
        label=target+"-c49d2ae8-"+kind
        before=a.observations/label
        d=a.output.resolve()/label
        d.mkdir()
        (d/"providers").symlink_to((before/"providers").resolve(),target_is_directory=True)
        base=bytearray((before/original.name).read_bytes())
        at=versions[target]["cases"][label]["target"]["start"]
        base[at:at+len(packed)]=packed
        meanings=demands(base)
        assert meanings==demands(buf)
        f=d/original.name
        f.write_bytes(base)
        f.chmod(0o755)
        env=dict(os.environ)
        for key in ("LD_PRELOAD","LD_LIBRARY_PATH","LD_AUDIT","NIX_CONFIG","NIX_REMOTE"):
            env.pop(key,None)
        env.update(LD_DEBUG="libs",NIX_CONF_DIR=str(d/"empty-conf"),NIX_USER_CONF_FILES="/dev/null")
        exe=f if target=="cli" else Path(suite["sources"]["cli"]["path"])
        if target=="lib":
            env["LD_PRELOAD"]=str(f)
        run=subprocess.run([exe,"--extra-experimental-features","nix-command","--offline","--store","dummy://","store","info","--json"],env=env,capture_output=True,timeout=30)
        loads=[line.split("calling init: ",1)[1].strip() for line in run.stderr.decode().splitlines() if "calling init: " in line]
        provider=Path(suite["sources"][target]["provider"])
        assert str(d/"providers"/provider.name) in loads
        assert run.returncode==0 and json.loads(run.stdout)=={"trusted":True,"url":"dummy://"}
        result[label]={"input":sha(buf),"repacked":sha(base),"old_table":view["sha"],
                       "new_table":sha(packed),"ordered_demands":sha(json.dumps(meanings).encode()),"roots":len(groups),"children":sum(len(aux)for _,aux in groups),
                       "different_table_bytes":sum(x!=y for x,y in zip(packed,buf[start:])),
                       "reached_origin_provider":provider.name,"client":json.loads(run.stdout)}
print(json.dumps(result,indent=2))
