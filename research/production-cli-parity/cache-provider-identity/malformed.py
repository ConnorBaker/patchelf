"""Observe first matched invalid descriptors and broken segment layout in the proposed loader."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

def sha(b): return hashlib.sha256(b).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("fixture","loader","libc","editor","out"):
        p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args()
    recorded=json.loads((a.fixture/"result.json").read_text())
    assert sha(a.loader.read_bytes())==recorded["tools"]["loader"]
    a.out.mkdir(exist_ok=True,parents=True)
    stage=Path(tempfile.mkdtemp(dir=a.out,prefix="malformed-")).resolve()
    shutil.copyfile(a.fixture/"app",stage/"app")
    old,=set(Path(k).parent for k in recorded["providers"] if "-providers-A/" in k)
    new,=set(Path(k).parent for k in recorded["providers"] if "-providers-B/" in k)
    raw=(a.fixture/"rebuild-hidden-lean").read_bytes()
    assert raw[:6]==b"\x7fELF\x02\x01"
    start,=struct.unpack_from("<Q",raw,32);stride,count=struct.unpack_from("<HH",raw,54)
    ph=[struct.unpack_from("<II6Q",raw,start+i*stride) for i in range(count)]
    def locate(va,n):
        lo,=[r for r in ph if r[0]==1 and r[3]<=va and va+n<=r[3]+r[5]]
        return lo[2]+va-lo[3]
    dynamic,=[r for r in ph if r[0]==2]
    rows={}
    for i in range(dynamic[2],dynamic[2]+dynamic[5],16):
        k,v=struct.unpack_from("<QQ",raw,i)
        if not k:break
        rows.setdefault(k,[]).append(v)
    st,=rows[5];run,=rows[29];at=locate(st+run,len(bytes(str(new),"utf-8"))+1)
    before=str(new).encode()+b"\0";after=str(old).encode()+b"\0"
    assert len(before)==len(after) and raw[at:at+len(before)]==before
    ordinary_a=bytearray(raw);ordinary_a[at:at+len(before)]=after
    starts=[]
    for idx,r in enumerate(ph):
        if r[0]!=4:continue
        base=locate(r[3],r[6]);assert base==r[2] and r[7]==4 and r[6]==r[5]
        pos=base;end=base+r[6]
        while pos+12<=end:
            ns,ds,kind=struct.unpack_from("<III",raw,pos);desc=pos+12+(ns+3)//4*4
            assert desc+ds<=end
            if kind==0x63a86cb6 and raw[pos+12:pos+12+ns]==b"NixOS\0":
                assert raw[pos:desc+ds]==ordinary_a[pos:desc+ds] and raw[desc+ds-2:desc+ds]==b"\0\0"
                starts.append((idx,pos,desc,ds))
            pos=desc+(ds+3)//4*4
    assert len(starts)==2 and starts[0][0]!=starts[1][0]
    first,second=starts
    assert str(old/"libmark.so").encode() in raw[first[2]:first[2]+first[3]]
    assert str(new/"libmark.so").encode() in raw[second[2]:second[2]+second[3]]
    def run(file,override=False):
        shutil.copyfile(file,stage/"librequest.so")
        libs=str(a.libc)+(":"+str(new) if override else "")
        r=subprocess.run([a.loader,"--inhibit-cache","--library-path",libs,stage/"app"],
                         env={"LC_ALL":"C","LD_DEBUG":"libs"},capture_output=True,text=True,timeout=10)
        assert r.returncode==0, r.stderr[-500:]
        value,path=r.stdout.strip().splitlines()
        hits=[s.strip() for s in re.findall(r"trying cached file=([^\n]+)",r.stderr)
              if s.startswith(str(old)+"/") or s.startswith(str(new)+"/")]
        return dict(value=int(value),provider=path,hits=hits)
    def bad_tail(b):
        b[first[2]+first[3]-1]=ord("!")
    def other(b):
        struct.pack_into("<I",b,first[1]+8,7)
    def overflow(b):
        struct.pack_into("<I",b,first[1],0xffffffff)
    def bad_other(b):
        other(b);overflow(b)
    cases=[("original-order",lambda b:None,37,old),("matched-invalid-descriptor",bad_tail,37,None),
           ("unrelated-valid-header",other,91,new),("unrelated-overrun",bad_other,91,new),
           ("matching-fields-overrun",overflow,91,new)]
    results=[]
    for case,edit,n,hit in cases:
        blob=bytearray(ordinary_a);edit(blob);src=stage/case;src.write_bytes(blob)
        seen=run(src);over=run(src,True)
        assert seen["value"]==n and seen["provider"]==str((old if n==37 else new)/"libmark.so")
        assert seen["hits"]==([str(hit/"libmark.so")] if hit else [])
        assert over==dict(value=91,provider=str(new/"libmark.so"),hits=[])
        # Request a changed path without changing the provider keys.
        dst=stage/(case+"-edited");dst.write_bytes(b"destination sentinel")
        job=subprocess.run([a.editor,"--set-rpath",new,"--output",dst,src],capture_output=True,text=True)
        row=dict(case=case,input=sha(blob),changed_from_ordinary_a=[i for i,(x,y) in enumerate(zip(ordinary_a,blob,strict=True)) if x!=y],
                 loader=seen,override=over,edit_exit=job.returncode)
        if job.returncode:
            assert dst.read_bytes()==b"destination sentinel"
            row.update(sentinel=True,diagnostic=job.stderr.strip())
        else:
            edited=run(dst)
            assert edited==dict(value=91,provider=str(new/"libmark.so"),hits=[]),edited
            row.update(output=sha(dst.read_bytes()),edited_loader=edited)
        assert src.read_bytes()==blob
        results.append(row)
    # Ordinary one-note input, identical to the original hidden case from replay.py.
    host=[]
    for label,opts,want in (("path",["--set-rpath",new],88),("needed",["--replace-needed","libalias.so","libmark.so"],37),
                            ("both",["--set-rpath",new,"--replace-needed","libalias.so","libmark.so"],91)):
        src=a.fixture/"hidden";dst=stage/(label+"-guard");dst.write_bytes(b"destination sentinel")
        r=subprocess.run([a.editor,*opts,"--output",dst,src],capture_output=True,text=True)
        row=dict(case=label,exit=r.returncode)
        if r.returncode:
            assert dst.read_bytes()==b"destination sentinel";row.update(sentinel=True,diagnostic=r.stderr.strip())
        else:
            seen=run(dst);assert seen["value"]==want and seen["hits"]==[],seen
            row.update(loader=seen,output=sha(dst.read_bytes()))
        host.append(row)
    out=dict(source=sha(raw),ordinary_a=sha(ordinary_a),requested_runpath=str(old),new_runpath=str(new),first=first,
             second=second,changed_runpath_start=at,loader=sha(a.loader.read_bytes()),editor=sha(a.editor.read_bytes()),cases=results,hidden_single=host)
    print(json.dumps(out,indent=2))
if __name__=="__main__":main()
