"""Independent same-address placement witness for the PPC64 residual-string fixture."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ("source","provider","qemu","loader","editor","out"):
    p.add_argument(key, type=Path)
a = p.parse_args()
work = a.out.resolve()
work.mkdir()
(work/"a").mkdir()
shutil.copy2(a.provider,work/"a/libtest.so")
original = a.source.read_bytes()
sha = lambda b: hashlib.sha256(b).hexdigest()

def layout(data):
    head=struct.unpack_from(">16sHHIQQQIHHHHHH",data)
    assert head[0][:6]==b"\x7fELF\x02\x02" and head[2]==21
    sh=[struct.unpack_from(">IIQQQQIIQQ",data,head[6]+i*head[11]) for i in range(head[12])]
    dyn,=[s for s in sh if s[1]==6]
    table=sh[dyn[6]]
    ph=[struct.unpack_from(">IIQQQQQQ",data,head[5]+i*head[9]) for i in range(head[10])]
    return head,sh,dyn,table,ph

def cstring(data,pool,off):
    return data[pool[4]+off:data.index(0,pool[4]+off,pool[4]+pool[5])]

def view(path):
    data=path.read_bytes()
    _,_,dyn,pool,ph=layout(data)
    entries=list(struct.iter_unpack(">QQ",data[dyn[4]:dyn[4]+dyn[5]]))
    stop=next(i for i,r in enumerate(entries) if r[0]==0)
    pathix,=[v for t,v in entries[:stop] if t==29]
    sz,=[v for t,v in entries[:stop] if t==10]
    addr,=[v for t,v in entries[:stop] if t==5]
    owner,=[h for h in ph if h[0]==1 and h[3]<=addr and addr+sz<=h[3]+h[5]]
    assert owner[2]+addr-owner[3]==pool[4] and pool[5]==sz
    residual,=[cstring(data,pool,i) for t,i in entries[stop+1:] if t==1]
    proc=subprocess.run([a.qemu,a.loader,"--list",path],capture_output=True,
                        cwd=work,env={"PATH":"/usr/bin:/bin","LANG":"C"})
    return dict(file=sha(data),size=len(data),pool=pool[3:6],path=cstring(data,pool,pathix).decode(),
                index=pathix,residual=residual.decode(),guest_list=proc.returncode,
                resolved_local=b"/a/libtest.so" in proc.stdout,headers=sha(data[64:64+56*len(ph)]))

# Recreate the residual NEEDED row from the unmodified upstream fixture.
_,_,original_dynamic,_,_=layout(original)
row_offsets=range(original_dynamic[4],original_dynamic[4]+original_dynamic[5],16)
stop=next(at for at in row_offsets if struct.unpack_from(">Q",original,at)[0]==0)
path_index,=[struct.unpack_from(">Q",original,at+8)[0] for at in row_offsets
             if at<stop and struct.unpack_from(">Q",original,at)[0]==29]
assert stop+32<=original_dynamic[4]+original_dynamic[5]
raw=bytearray(original)
struct.pack_into(">QQ",raw,stop+16,1,path_index+1)
raw=bytes(raw)
src=work/"original";src.write_bytes(raw);src.chmod(0o755)
head,sh,dyn,pool,ph=layout(raw)
end=pool[4]+pool[5]
limit=min(s[4] for s in sh if s[1]!=8 and s[5] and s[4]>=end)
assert limit-end==10 and raw[end:limit]==bytes(10)
records={}
for name,text in (("short","/other"),("exact","$ORIGIN/a"),("over","$ORIGIN/ab")):
    content=text.encode()+bytes(1)
    if len(content)>limit-end:
        records[name]=dict(bytes_required=len(content),gap=limit-end);continue
    data=bytearray(raw)
    data[end:end+len(content)]=content
    newsize=pool[5]+len(content)
    struct.pack_into(">Q",data,head[6]+head[11]*dyn[6]+32,newsize)
    for at in range(dyn[4],dyn[4]+dyn[5],16):
        tag=struct.unpack_from(">Q",raw,at)[0]
        if tag==0: break
        if tag==10:struct.pack_into(">Q",data,at+8,newsize)
        if tag==29:struct.pack_into(">Q",data,at+8,pool[5])
    target=work/name;target.write_bytes(data);target.chmod(0o755)
    info=view(target)
    assert info["path"]==text and info["residual"]==view(src)["residual"]
    assert info["headers"]==view(src)["headers"] and len(raw)==len(data)
    assert subprocess.check_output([a.editor,"--print-rpath",target]).rstrip()==text.encode()
    info["changed_offsets"]=[i for i,(x,y) in enumerate(zip(raw,data)) if x!=y]
    records[name]=info
assert records["exact"]["resolved_local"] and records["exact"]["guest_list"]==0
assert not view(src)["resolved_local"] and view(src)["guest_list"]==127
assert a.source.read_bytes()==original
print(json.dumps(dict(fixture=sha(original),source=view(src),guest_loader=sha(a.loader.read_bytes()),qemu=sha(a.qemu.read_bytes()),
    provider=sha(a.provider.read_bytes()),reader=sha(a.editor.read_bytes()),cases=records),indent=2))
