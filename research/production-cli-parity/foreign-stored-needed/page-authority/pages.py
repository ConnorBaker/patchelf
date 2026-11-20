"""Test ordered file-page authority against a patched native loader and actual publication."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


p = argparse.ArgumentParser(description=__doc__)
for key in ("candidate","previous","world","loader","libc","generator","production"):
    p.add_argument("--"+key, required=True, type=Path)
a=p.parse_args()
exe,old,world,ld,libc,gen,prod=[v.resolve() for v in vars(a).values()]
spec=importlib.util.spec_from_file_location("pages",gen)
generator=importlib.util.module_from_spec(spec)
spec.loader.exec_module(generator)
root=Path(__file__).resolve().parent
result={"executables":{"now":digest(exe.read_bytes()),"previous":digest(old.read_bytes()),"loader":digest(ld.read_bytes())},
        "generator":digest(gen.read_bytes()),"page":os.sysconf("SC_PAGE_SIZE"),"rows":{}}
assert result["page"]==4096
providers=json.loads((world/"result.json").read_text())["providers"]
pa,pb=sorted({Path(v).parent for v in providers},key=lambda v:v.name[-1])


def run(args,wd,code=0,env=None):
    job=subprocess.run(args,cwd=wd,env=env,capture_output=True,timeout=30)
    assert job.returncode==code,(args,job.returncode,code,job.stderr)
    return job


def observe(path,wd,expected):
    (wd/"librequest.so").write_bytes(path.read_bytes())
    job=run([ld,"--inhibit-cache","--library-path",libc,wd/"app"],wd,env={"LC_ALL":"C","LD_DEBUG":"libs"})
    value,lib=job.stdout.decode().splitlines()
    assert int(value)==expected and Path(lib)==(pa if expected==35 else pb)/"libalias.so"
    cached=any(b"trying cached file=" in line and os.fsencode(pa) in line for line in job.stderr.splitlines())
    return {"value":expected,"provider":lib,"cache_hit_A":cached}


def edit(data,extra_offset,memsz):
    data=bytearray(data)
    base=struct.unpack_from("<Q",data,32)[0]
    stride,count=struct.unpack_from("<HH",data,54)
    for i in range(count):
        at=base+i*stride
        row=list(struct.unpack_from("<II6Q",data,at))
        if row[0]==1 and row[5]==1:
            row[2:5]=[0x26000+extra_offset,0x36000+extra_offset,0x36000+extra_offset]
            row[6]=memsz
            struct.pack_into("<II6Q",data,at,*row)
            return bytes(data)
    raise ValueError("missing one-byte LOAD")


with tempfile.TemporaryDirectory(prefix="page-note-") as tmp:
    wd=Path(tmp);app=wd/"app";app.write_bytes((world/"app").read_bytes());app.chmod(0o755)
    source=(world/"hidden").read_bytes()
    conflict=generator.fixture(source,True,256)
    same=generator.fixture(source,False,256)
    boundary=generator.fixture(source,True,4096)
    allclear=bytearray(boundary)
    assert allclear[0x2600c:0x26012]==b'NixOS\0'
    allclear[0x2600c]=ord("X")
    for label,body,expected_count,wanted in [
        ("different_files_same_effective_cache",conflict,1,0),
        ("same_affine",same,0,0),
        ("worlds_disagree",boundary,None,1),
        ("two_distinct_empty_note_windows",bytes(allclear),0,0),
        ("bss_begins_after_note",edit(conflict,0xd3,2),1,1),
        ("bss_overlaps_last_note_byte",edit(conflict,0xd2,2),None,1),
    ]:
        src=wd/label;src.write_bytes(body)
        observation=run(["lake","env","lean","--run",root.parent/"mapped/Probe.lean",src],prod/"lean").stdout.decode()
        if expected_count is None:
            assert " ERROR " in observation
        else:
            assert " COUNT "+str(expected_count)+"\n" in observation
        before=observe(src,wd,35)
        row={"source":digest(body),"observed":observation.strip().replace(str(src),label),"before":before}
        if label=="two_distinct_empty_note_windows":
            frame=run(["lake","env","lean","--run",root/"FrameProbe.lean",src],prod/"lean").stdout.decode().splitlines()
            assert "90112 212" in frame and "155648 212" in frame
            row["both_framed_windows"]=[[90112,212],[155648,212]]
        for kind,tool,code in [("prior",old,int(label.startswith("bss_"))),("now",exe,wanted)]:
            dest=wd/(label+kind);dest.write_bytes(b"sentinel")
            job=run([tool,"--set-rpath",pb,"--output",dest,src],wd,code)
            assert src.read_bytes()==body
            entry={"status":code,"stderr":job.stderr.decode().strip(),"output":digest(dest.read_bytes())}
            if code:
                assert dest.read_bytes()==b"sentinel"
            else:
                stale=kind=="prior" and before["cache_hit_A"]
                actual=observe(dest,wd,35 if stale else 88)
                assert actual["cache_hit_A"]==stale
                entry["after"]=actual
            row[kind]=entry
        result["rows"][label]=row
print(json.dumps(result,indent=2))
