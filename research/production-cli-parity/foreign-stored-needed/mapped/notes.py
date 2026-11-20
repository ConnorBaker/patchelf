"""Compare mapped NOTE election, the actual public command and immutable destinations."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


parser = argparse.ArgumentParser(description=__doc__)
for name in ("candidate", "previous", "oracle", "production", "fixture"):
    parser.add_argument("--" + name, type=Path, required=True)
parser.add_argument("--stop-segment", action="store_true", help="bounded malformed records end this segment")
args = parser.parse_args()
exe, prev, oracle, production, fixture = (p.resolve() for p in (args.candidate,args.previous,args.oracle,args.production,args.fixture))
probe = Path(__file__).resolve().with_name("Probe.lean")
old, new = ".note.nixos.ldcache", ".note.nixos.hidden0"


def run(argv, cwd, expected=0):
    job = subprocess.run(argv,cwd=cwd,capture_output=True,timeout=30)
    assert job.returncode == expected,(argv,job.returncode,expected,job.stderr)
    return job


def hide(data, newname):
    a, b = (s.encode()+b"\0" for s in (old,newname))
    assert len(a) == len(b) and data.count(a) == 1
    return data.replace(a,b)


def headers(data):
    assert data[:6] == b"\x7fELF\x02\x02"
    at = struct.unpack_from(">Q",data,32)[0]
    stride,count = struct.unpack_from(">HH",data,54)
    return [(at+i*stride,struct.unpack_from(">II6Q",data,at+i*stride)) for i in range(count)]


def row(data, kind):
    return next((at,h) for at,h in headers(data) if h[0]==kind)


def edit(data, updates):
    out = bytearray(data)
    for loc,fmt,value in updates:
        struct.pack_into(">"+fmt,out,loc,value)
    return bytes(out)


def note_fields(data,**kwargs):
    base,_ = row(data,4)
    loc = {"offset":8,"addr":16,"filesz":32,"memsz":40,"align":48}
    return edit(data,[(base+loc[k],"Q",v) for k,v in kwargs.items()])


def proposed_selection(data):
    """Bounded translation of the pinned proposed glibc's first matching descriptor."""
    ph=[h for _,h in headers(data)]
    for k,_,_,va,_,_,size,alignment in ph:
        if k!=4: continue
        load=next((q for q in ph if q[0]==1 and q[3]<=va and va+size<=q[3]+q[6]),None)
        if load is None: continue
        align=max(4,alignment)
        if align & (align-1): continue
        start=load[2]+va-load[3]
        assert start+size<=len(data)
        offset=0
        while offset+12<=size:
            at=start+offset
            ns,ds,kind=struct.unpack_from(">III",data,at)
            dstart=(12+ns+align-1)//align*align
            if offset+dstart+ds>size: break
            desc=data[at+dstart:at+dstart+ds]
            if kind==0x63a86cb6 and ns==6 and data[at+12:at+18]==b"NixOS\0":
                if not desc.endswith(b"\0\0"): return {"selection":"invalid-first","record":at}
                return {"selection":"descriptor","record":at,"descriptor":digest(desc)}
            offset+=(dstart+ds+align-1)//align*align
    return {"selection":"absent"}


def claim(source,opts,expected,wd):
    dest = wd/"sentinel"
    orig=source.read_bytes()
    dest.write_bytes(b"sentinel")
    r=run([exe,*opts,"--output",dest,source],wd,expected)
    assert source.read_bytes()==orig
    if expected:
        assert dest.read_bytes()==b"sentinel"
    return {"exit":r.returncode,"dest":digest(dest.read_bytes()),"error":r.stderr.decode().strip()}


res={"bins":{k:digest(v.read_bytes()) for k,v in (("candidate",exe),("before_guard",prev),("C",oracle))},
     "source":digest(fixture.read_bytes()),"cases":{}}
with tempfile.TemporaryDirectory(prefix="mapped-notes-") as tmp:
    wd=Path(tmp)
    cached=wd/"cached"
    run([oracle,"--build-resolution-cache","--output",cached,fixture],wd)
    physical=cached.read_bytes()
    hidden=hide(physical,new)
    note_at,note=row(hidden,4)
    assert note[2]==0x20000
    hidden_file=wd/"hidden"
    hidden_file.write_bytes(hidden)
    double=wd/"double"
    run([oracle,"--build-resolution-cache","--output",double,hidden_file],wd)
    doubled=hide(double.read_bytes(),".note.nixos.hidden1")
    # Infer actual mapped note offset from virtual address in source PHT order.
    origins=[]
    for _,n in headers(doubled):
        if n[0]!=4: continue
        loads=[h for _,h in headers(doubled) if h[0]==1 and h[3]<=n[3] and n[3]+n[6]<=h[3]+h[5]]
        assert len(loads)==1
        loc=loads[0][2]+n[3]-loads[0][3]
        _,ds,kind=struct.unpack_from(">III",doubled,loc)
        assert kind==0x63a86cb6
        origins.append((loc,loc+20,ds))
    assert len(origins)==2 and origins[0][0]!=origins[1][0]
    # Corrupt just the first selected descriptor's last NUL. The proposed reader stops there.
    badfirst=edit(doubled,[(origins[0][1]+origins[0][2]-1,"B",65)])
    alias=bytearray(hidden)
    stack_at,_=row(hidden,0x6474e551)
    alias[stack_at:stack_at+56]=hidden[note_at:note_at+56]
    # An ordinary unknown note in the same mapped bytes as the DT_NEEDED value.
    input_data=fixture.read_bytes()
    stack_at,_=row(input_data,0x6474e551)
    _,dyn=row(input_data,2)
    at=next(pos for pos in range(dyn[2],dyn[2]+dyn[5],16) if struct.unpack_from(">Q",input_data,pos)[0]==1)
    val=struct.unpack_from(">Q",input_data,at+8)[0]
    assert val<256
    relevant=bytearray(input_data)
    struct.pack_into(">II6Q",relevant,stack_at,4,4,at,dyn[3]+at-dyn[2],0,16,16,4)
    assert struct.unpack_from(">III",relevant,at)==(0,1,0)
    cases=[
        ("canonical",physical,1,1),("hidden",hidden,1,1),
        ("file_origin_decoy",note_fields(hidden,offset=0),1,1),
        ("empty_file_extent",note_fields(hidden,filesz=0),1,1),
        ("empty_mem_extent",note_fields(hidden,memsz=0),0,0),
        ("unmapped_decoy",note_fields(hidden,addr=0x77000000),0,0),
        ("invalid_alignment",note_fields(hidden,align=6),0,0),
        ("note_aliases",bytes(alias),2,1),("double_record",doubled,2,1),
        ("first_invalid_then_valid",badfirst,2,1),
        ("malformed_unrelated_then_valid",edit(doubled,[(origins[0][0],"I",0xffffffff)]),1 if args.stop_segment else None,1),
        ("licensed_overlap",bytes(relevant),0,1),
    ]
    inputs=[]
    for label,body,num,status in cases:
        src=wd/label
        src.write_bytes(body)
        rec=claim(src,["--replace-needed","libtest.so","test.so"],status,wd)
        rec.update(source=digest(body),expected_headers=num,proposed_selection=proposed_selection(body))
        if status:
            dest=wd/(label+"-before")
            before=run([prev,"--replace-needed","libtest.so","test.so","--output",dest,src],wd,1 if label=="canonical" else 0)
            rec["previous_exit"]=before.returncode
            if label=="licensed_overlap":
                unchanged=claim(src,["--replace-needed","libtest.so","libtest.so"],0,wd)
                assert unchanged["dest"]==digest(body)
                rec["equal_word_control"]=unchanged
        res["cases"][label]=rec
        inputs.append(src)
    probe_run=run(["lake","env","lean","--run",probe,*inputs],production/"lean")
    label=None
    for line in probe_run.stdout.decode().splitlines():
        if " COUNT " in line:
            path,_,size=line.partition(" COUNT ")
            label=Path(path).name
            rec=res["cases"][label]
            assert int(size)==rec["expected_headers"]
            rec["rows"]=[]
        elif " ERROR " in line:
            path,_,why=line.partition(" ERROR ")
            label=Path(path).name
            assert res["cases"][label]["expected_headers"] is None and "malformed mapped NOTE" in why
            res["cases"][label]["reader_error"]=why
        else:
            assert label,line
            fields=line.split()
            assert len(fields)==8,line
            res["cases"][label]["rows"].append([*map(int,fields[:-1]),fields[-1]=="true"])
    both=res["cases"]["double_record"]["rows"]
    if args.stop_segment:
        later = res["cases"]["malformed_unrelated_then_valid"]["rows"]
        assert [n[3] for n in later] == [origins[1][0]]
    assert [n[3] for n in both]==[n[0] for n in origins]
    assert [n[-1] for n in res["cases"]["first_invalid_then_valid"]["rows"]]==[False,True]
    assert [n[3] for n in res["cases"]["note_aliases"]["rows"]]==[note[2],note[2]]
    assert res["cases"]["double_record"]["proposed_selection"]["record"]==origins[0][0]
    assert res["cases"]["first_invalid_then_valid"]["proposed_selection"]["selection"]=="invalid-first"
    assert res["cases"]["malformed_unrelated_then_valid"]["proposed_selection"]["record"]==origins[1][0]
    for tag,opts in [
        ("set_path_alone",["--set-rpath","/lib"]),
        ("remove_path_alone",["--remove-rpath"]),
        ("compound_path_needed",["--set-rpath","/lib","--replace-needed","libtest.so","test.so"]),
    ]:
        job=claim(hidden_file,opts,1,wd)
        before=run([prev,*opts,"--output",wd/(tag+"-previous"),hidden_file],wd)
        job["previous_exit"]=before.returncode
        res["cases"][tag]=job
        assert "mapped NixOS" in job["error"],(tag,job)
    grow=["--add-rpath","tail"]
    earlier=run([prev,*grow,"--output",wd/"prior-grow",hidden_file],wd,1)
    later=claim(hidden_file,grow,1,wd)
    assert earlier.stderr.decode().strip()==later["error"]
    res["cases"]["unavailable_growth_precedes_cache_check"]=later
print(json.dumps(res,indent=2))
