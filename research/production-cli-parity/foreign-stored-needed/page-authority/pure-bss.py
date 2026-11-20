"""Exercise the Linux pure-BSS prefix and a zero-length control on a PPC-independent AArch64 DSO."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
for flag in ("world","generator","candidate","prior","project","loader","libc"):
    p.add_argument("--"+flag,type=Path,required=True)
args=p.parse_args();world,gen,exe,old,project,ld,libc=[x.resolve() for x in vars(args).values()]
spec=importlib.util.spec_from_file_location("pages",gen)
fixture=importlib.util.module_from_spec(spec);spec.loader.exec_module(fixture)
data=fixture.fixture((world/"hidden").read_bytes(),False,256)
ph=struct.unpack_from("<Q",data,32)[0]
width,num=struct.unpack_from("<HH",data,54)
pos=next(ph+width*i for i in range(num) if struct.unpack_from("<II6Q",data,ph+width*i)[5]==1 and
         struct.unpack_from("<I",data,ph+width*i)[0]==1)
source_info=json.loads((world/"result.json").read_text());pa,pb=sorted({Path(x).parent for x in source_info["providers"]},key=lambda x:x.name[-1])
out={"candidates":{str(x):hashlib.sha256(x.read_bytes()).hexdigest() for x in (exe,old)},"cases":{}}
def run(argv,wd,code=0,env=None):
    proc=subprocess.run(argv,cwd=wd,env=env,capture_output=True,timeout=15)
    assert proc.returncode==code,(argv,code,proc.returncode,proc.stderr)
    return proc
with tempfile.TemporaryDirectory(prefix="pure-bss-note-") as temp:
    wd=Path(temp)
    app=wd/"app";app.write_bytes((world/"app").read_bytes());app.chmod(0o755)
    for memsize in (0,1):
        body=bytearray(data);struct.pack_into("<QQ",body,pos+32,0,memsize)
        src=wd/("mem"+str(memsize));src.write_bytes(body)
        row={"source":hashlib.sha256(body).hexdigest()}
        for key,tool,status in [("prior",old,0),("candidate",exe,memsize)]:
            dest=wd/"librequest.so";dest.write_bytes(b"sentinel")
            job=run([tool,"--set-rpath",pb,"--output",dest,src],wd,status)
            assert src.read_bytes()==body
            row[key]={"exit":job.returncode,"stderr":job.stderr.decode().strip()}
            if status:
                assert dest.read_bytes()==b"sentinel" and b"mapped NOTE lacks a complete file origin" in job.stderr
            else:
                read=run([ld,"--inhibit-cache","--library-path",libc,app],wd,0,{"LC_ALL":"C"})
                value,found=read.stdout.decode().splitlines()
                assert int(value)==88 and Path(found)==pb/"libalias.so"
                row[key]["guest"]=int(value)
        observation=run(["lake","env","lean","--run",Path(__file__).resolve().parent.parent/"mapped/Probe.lean",src],project/"lean")
        expected=" ERROR mapped NOTE lacks a complete file origin" if memsize else " COUNT 0"
        assert expected in observation.stdout.decode()
        row["reader"]=observation.stdout.decode().strip().replace(str(src),"source")
        out["cases"][str(memsize)]=row
print(json.dumps(out,indent=2))
