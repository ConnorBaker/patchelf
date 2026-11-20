"""Compare an actual file debugger's selected static-object contents across dependency edits."""
import argparse, hashlib, json, os, re, shutil, struct, subprocess, tempfile
from pathlib import Path
p = argparse.ArgumentParser()
for key in ("fixture", "editor", "qemu", "sysroot", "gdb"):
    p.add_argument(key,type=Path)
a=p.parse_args()
def digest(b): return hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as directory:
    work=Path(directory); (work/"a").mkdir()
    shutil.copy2(a.fixture/"old.so",work/"a/libchoice.so")
    for name in ("li_X","VER_2"): shutil.copy2(a.fixture/"both.so",work/"a"/name)
    original=bytearray((a.fixture/"one").read_bytes())
    struct.pack_into("<I",original,0x6fd8,0x85a2)
    struct.pack_into("<H",original,0x55b6,8)
    struct.pack_into("<H",original,0x55c6,58)
    assert digest(original)=="9e38df393b01a1d1a5f33728bba4854e4f7607d172b6eba968a10da6ed5f45f6"
    cases={}
    for key,va,width,name in (("overlap",0x8008,6,"VER_2"),("adjacent",0x800e,2,"VER_2"),
            ("identical-bytes",0x8008,2,"li_X"),("one-more-byte",0x8008,3,"li_X")):
        b=original.copy(); struct.pack_into("<IIBBH",b,0x4004+7*16+4,va,width,0x11,0,1)
        src=work/key;src.write_bytes(b);src.chmod(0o755)
        dst=work/(key+".out");dst.write_bytes(b"untouched");dst.chmod(0o755)
        env={"PATH":"/usr/bin:/bin","LC_ALL":"C"}
        def read(path):
            g=subprocess.run([a.gdb,"-nx","-batch","-ex","info address a","-ex",f"x/{width}bx &a",path],
                             capture_output=True,env=env,timeout=30,check=True)
            lines=g.stdout.decode().splitlines()
            assert f'0x{va:x}' in lines[0] and "<a>" in lines[-1],lines
            data=bytes(int(x,16) for x in re.findall(r"0x([0-9a-f]{2})\b",lines[-1].split(":",1)[1]))
            assert len(data)==width
            q=subprocess.run([a.qemu,"-L",a.sysroot,path],capture_output=True,env=env,timeout=20)
            return {"gdb":lines[-1],"object_bytes":data.hex(),"guest":q.returncode,"sha256":digest(path.read_bytes())}
        pre=read(src)
        assert pre["guest"]==35
        r=subprocess.run([a.editor,"--replace-needed","libchoice.so",name,"--output",dst,src],capture_output=True,env=env,timeout=25)
        row={"source":pre,"returncode":r.returncode,"diagnostic":r.stderr.decode().strip(),"destination_untouched":dst.read_bytes()==b"untouched"}
        if r.returncode==0:
            row["target"]=read(dst)
            row["same_object"]=row["target"]["object_bytes"]==pre["object_bytes"]
        else: assert row["destination_untouched"]
        assert src.read_bytes()==b
        cases[key]=row
    print(json.dumps({"editor":digest(a.editor.read_bytes()),"gdb":subprocess.check_output([a.gdb,"--version"],text=True).splitlines()[0],"cases":cases},indent=2))
