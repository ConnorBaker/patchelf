"""Real Linux executions that discriminate footprint transport and read coverage."""
from pathlib import Path
import os, shutil, struct, subprocess
P=Path(__file__).resolve().parent
def run(sdk,env,w):
    original=(w/"watch-8").read_bytes()
    base=65536
    current=bytearray(original)
    struct.pack_into("<Q",current,448,1)
    struct.pack_into("<Q",current,32,64+base)
    struct.pack_into("<Q",current,72,base)
    struct.pack_into("<Q",current,128,408+base)
    dest=w/"shifted"
    dest.write_bytes(current + bytes(base-len(current)) + current)
    def native(f):
        f.chmod(0o755)
        return subprocess.run([f],timeout=5).returncode
    rows={}
    for mode in ["original","elected"]:
        out=w/("shift-"+mode)
        r=subprocess.run([sdk/"lean","--run",P/"Phases.lean",w/"watch-8",dest,mode,out],
                         capture_output=True,text=True,env=env,check=True,cwd=w)
        b=out.read_bytes()
        rows[mode]=dict(trace=r.stdout.strip(),kernel=native(out),old=b[328:336].hex(),new=b[base+328:base+336].hex())
    assert rows["original"]["kernel"]==1 and rows["elected"]["kernel"]==0
    alternate=bytearray(original)
    code=bytearray(original[356:376]);struct.pack_into("<I",code,8,0x53000000)
    alternate[384:404]=code;struct.pack_into("<Q",alternate,24,0x400180)
    assert alternate[328]==original[328] and alternate[356:376]==original[356:376]
    zero=bytearray(original);struct.pack_into("<Q",zero,104,4096)
    load,=struct.unpack_from("<I",zero,360);struct.pack_into("<I",zero,360,(load&~(4095<<10))|(3000<<10))
    for mode,image in [("new-entry",alternate),("partial-eof",zero)]:
        f=w/mode;f.write_bytes(image)
        trace=subprocess.check_output([sdk/"lean","--run",P/"Command.lean","inspect",f],text=True,env=env,cwd=w)
        rows[mode]=dict(trace=trace.strip(),kernel=native(f))
    assert rows["new-entry"]["kernel"]==1 and rows["partial-eof"]["kernel"]==0
    for own in [8,16]:
        for profile in ["bit","plain"]:
            src=w/f"watch-{own}"; out=w/'counted-out'; out.write_bytes(b"sentinel")
            r=subprocess.run([sdk/"lean","--run",P/"Command.lean",profile,src,"--force-rpath","--set-rpath","{counted}","--output",out,src],
                             capture_output=True,text=True,env=env,cwd=w)
            assert r.returncode==1 and out.read_bytes()==b"sentinel"
            rows[f"counted-{own}-{profile}"]=r.stderr.strip()
    return rows
