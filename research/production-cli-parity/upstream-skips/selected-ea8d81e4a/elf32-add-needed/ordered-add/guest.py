"""Compare all realized files on the pinned i386 interpreter, with each dependency present or withdrawn."""
from pathlib import Path
import argparse,hashlib,json,os,subprocess,tempfile
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("work",type=Path);p.add_argument("qemu",type=Path);p.add_argument("system",type=Path)
a=p.parse_args(); w=a.work.resolve(); q=a.qemu.resolve(); libs=a.system.resolve()
reports=[]
with tempfile.TemporaryDirectory(prefix="add-needed-libs-") as tmp:
    t=Path(tmp)
    for n in ["libfoo.so","libbar.so"]:(t/n).write_bytes((w/"inputs"/n).read_bytes())
    for layout in ["placed","compact"]:
        for n in ["ordinary","large"]:
            path=w/(n+"."+layout);path.chmod(0o755)
            for eager in (False,True):
                for absent in ("","libfoo.so","libbar.so"):
                    if absent:(t/absent).rename(t/"withdrawn")
                    try:
                        cmd=[q,libs/"ld-linux.so.2","--inhibit-cache","--library-path",str(t)+":"+str(libs),path]
                        env={"LC_ALL":"C","PATH":os.defpath}
                        if eager:env["LD_BIND_NOW"]="1"
                        r=subprocess.run(cmd,env=env,capture_output=True,timeout=15)
                    finally:
                        if absent:(t/"withdrawn").rename(t/absent)
                    assert (r.returncode==127 and absent.encode() in r.stderr) if absent else (r.returncode==0 and r.stdout==b'Hello World\n' and not r.stderr),(cmd,r)
                    reports.append([n,layout,eager,absent,r.returncode,hashlib.sha256(path.read_bytes()).hexdigest()])
print(json.dumps(reports))
