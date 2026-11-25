"""Probe the ordinary anchored edit and the two independent package readers."""
import json
import re
import runpy
import shutil
import struct
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE.parent/"header-reader/replay.py"))
h, run, req, digest = (prior[k] for k in ("h","run","request","digest"))
pin = "fa3251dfe37e043c824b2772552e9371ec28784602e2cbcace597c31015f6bc5"


def image(file):
    data = file.read_bytes()
    tags, _, debug, _, _, read = h["image"](data)
    _,_,ps,_ = h["directory"](data)
    dyn, = [p for _,p in ps if p[0] == 2]
    load, = [p for _,p in ps if p[0] == 1 and p[3] <= dyn[3] < p[3]+p[6]]
    slot, = [dyn[3]+16*i+8 for i,(t,_) in enumerate(struct.iter_unpack("<QQ",read(dyn[3],dyn[5]))) if t == 0x6ffffffc]
    words = [n for n, in struct.iter_unpack("<Q",read(tags[26],tags[28]))]
    return dict(load=load[3],dynamic=dyn[3],debug=debug,init=tags[25],fini=tags.get(13),array=tags[26],
                words=words,version=tags[0x6ffffffc],version_slot=slot)


def fixtures(w):
    h["sources"](w)
    def build(name,src,asm,cells):
        (w/asm).write_text("".join(f".global {s}\n.hidden {s}\n.type {s},%object\n.set {s},{a:#x}\n.size {s},1\n"
                                  for s,a in cells)+'.section .note.GNU-stack,"",%progbits\n')
        linked = Path("scratch/verdef-relocate/vexe-lld")
        run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map",
            "-o",linked,src,asm,cwd=w)
        shutil.copy2(w/linked,w/name)
    shutil.copyfile(HERE.parent/"header-reader/main.c",w/"vexe.c")
    old=json.loads((HERE.parent/"header-reader/receipt.json").read_text())["cases"]
    cases={name:int(old[name]["va"],16) for name in ("canonical","filesz","neighbor","alias")} | {"high-byte":0x200129}
    for name,va in cases.items():
        build(name,"vexe.c","watch.S",[("watched",va)])
        if name in old: assert digest(w/name) == old[name]["source"]
    shutil.copyfile(HERE/"pair.c",w/"pair.c")
    (w/"vexe.map").write_text("MYAPP_1.0 { global: exported_api; local: *; };\n")
    def pair(name,left,right):
        build(name,"pair.c","pair.S",[("watched",left),("second",right)])
    pair("pair-load",0x200128,0x200127)
    slot=image(w/"pair-load")["version_slot"]
    pair("pair-version",0x200127,slot)
    pair("pair-both",0x200128,slot)
    shutil.copy2(w/"high-byte",w/"padded")
    with (w/"padded").open("ab") as dest: dest.write(bytes(4*1024*1024))
    return {name:(name,req) for name in [*cases,"pair-load","pair-version","pair-both","padded"]} | {
        "barely-fits":("canonical","/lib/"+"r"*2045), "room-exhausted":("canonical","/lib/"+"r"*2225)}


def native(w, editor):
    assert digest(editor) == pin
    cases=fixtures(w)
    run("cc","-shared","-fPIC",prior["ROOT"]/"research/denotation/first-runpath/bounded.c","-o",w/"bounded.so")
    out=w/"subject"
    records={}
    for name,(file,path) in cases.items():
        src=w/file
        original=image(src)
        env=h["FIXED"] | {"ORIGINAL_DEBUG_SLOT":str(original["debug"]),"ORIGINAL_INIT_SLOT":str(original["init"]),
                          "ORIGINAL_DYNAMIC_ROOT":str(original["dynamic"]),"LD_PRELOAD":f"{w}/live.so:{w}/bounded.so"}
        def observe(f):
            result=run(f,env=env)
            actual={k:int(v) for k,v in re.findall(r"([a-z_]+)=(\d+)",result.stderr.decode())}
            bounded,=re.findall(r"bounded path \[(.*?)\]",result.stderr.decode())
            assert actual["value"] == 42 and actual["debug"] == original["debug"] and actual["old_writable"] == 0
            assert [actual[k] for k in ("live","old_live","same_debug","same_init")] == [1]*4
            return result.stdout.decode().strip(), bounded
        previous,absent=observe(src)
        assert absent == "<absent>"
        out.write_bytes(b"untouched destination")
        out.chmod(0o755)
        result=run(editor,"--print-rpath","--set-rpath",path,"--output",out,src,check=False)
        assert result.stdout == b"\n"
        row=dict(source=digest(src),request_bytes=len(path),original_process=previous,status=result.returncode,destination=digest(out))
        if result.returncode:
            assert name in ("high-byte","pair-both","padded","room-exhausted") and out.read_bytes() == b"untouched destination",name
            row["diagnostic"]=result.stderr.decode().strip()
        else:
            assert not result.stderr and run(editor,"--print-rpath",out).stdout == path.encode()+b"\n"
            assert observe(out) == (previous,path)
            final=image(out)
            assert final["dynamic"] == original["dynamic"] and final["debug"] == original["debug"]
            assert final["array"]+8 == original["array"] and final["words"] == [original["fini"],*original["words"]]
            row.update(gap=original["load"]-final["load"],process=previous,debug=final["debug"],versioned_call=42,
                       old_array=original["array"],old_cells=original["words"],new_cells=final["words"],
                       original_version_definition=original["version"],new_version_definition=final["version"])
        records[name]=row
    return dict(native=pin,cases=records)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-anchored-words-") as tmp:
        print(json.dumps(native(Path(tmp),Path(sys.argv[1]).resolve(strict=True)),indent=2))
