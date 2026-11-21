"""Recheck the exact selected product/capture, relocation laws and MIPS source controls."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ["sdk", "selected", "fixtures", "virtual-controls", "repository"]:
        parser.add_argument("--" + option, required=True, type=Path)
    args = parser.parse_args()
    q = args.selected.resolve()
    sdk = args.sdk.resolve() / "bin"
    files = Path(__file__).resolve().parent
    graph = json.loads(gzip.decompress((files / "bindings.json.gz").read_bytes()))
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        roots = [(t,t),(q/"lib",q/"src"),(q/"lower/lib",q/"lower/src")]
        env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"],
                   LEAN_PATH=os.pathsep.join(str(lib) for lib,src in roots))
        def run(*args, extra=None):
            return subprocess.check_output(args, cwd=t,env=env | (extra or {}),text=True)
        for name in ["TagCoordinates","Relocations","ProgramBacking","Track","ModeRelocs"]:
            file = name + ".lean"
            shutil.copyfile(files / file,t / file)
            run(sdk/"lean","-DwarningAsError=true","-o",name+".olean",file)
        for name,row in graph.items():
            rel = Path(*name.split("."))
            lib,src = next(pair for pair in roots if (pair[0]/rel.with_suffix(".olean")).is_file())
            a = lib/rel.with_suffix(".olean")
            p = src/rel.with_suffix(".lean")
            assert digest(a)==row["olean"] and digest(p)==row["source"],name
            deps = set()
            for dep in run(sdk/"lean","--deps",p).splitlines():
                for base,_ in roots:
                    path=Path(dep)
                    if path.is_relative_to(base):
                        deps.add(".".join(path.relative_to(base).with_suffix("").parts))
                        break
            assert deps==set(row["direct"]),name
        run(sdk/"leanchecker","ModeRelocs")
        base = "research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/"
        old = subprocess.check_output(["git","-C",args.repository,"show","44681c6e:"+base+"replay.py"])
        generator={"__name__":"previous_controls"}
        exec(compile(old,"original_replay.py","exec"),generator)
        orig=args.fixtures.resolve()
        inputs=[orig/n for n in ["free.elf","occupied.elf","provider.elf.occupied","provider.elf.prepared"]]
        for name in ["cache","split-different","split-order","two-active","watch-high","watch-low"]:
            p=t/name
            p.write_bytes(generator["prepare"](inputs[0].read_bytes(),name))
            inputs.append(p)
        inputs += [args.virtual_controls.resolve()/n for n in ["shadow-different.elf","shadow-equal.elf"]]
        source=inputs[3].read_bytes()
        _,start,size=generator["roots"](source)
        [(path,_,_)]=generator["slots"](source,start,size)
        rel=next(i for i in range(start,start+size,8) if struct.unpack_from("<I",source,i)[0]==17)
        # On this specific DSO the first LOAD has p_offset=p_vaddr=0.
        assert path==708 and struct.unpack_from("<I",source,rel+4)[0]==0x4b8
        aliases=[]
        for name,address in [("touch",path),("equal-overlap",path+1),("no-touch",path+4)]:
            b=bytearray(source)
            struct.pack_into("<I",b,rel+4,address)
            f=t/(name+".elf")
            f.write_bytes(b)
            aliases.append(f)
        inputs += [aliases[0],aliases[2]]
        for name,paths,log in [("Check",inputs,"cases.log"),("Alias",aliases,"alias.log")]:
            file=name+".lean"
            shutil.copyfile(files/file,t/file)
            result=run(sdk/"lean","-DwarningAsError=true",file,
                       extra={"MODE_RELOC_FILES":os.pathsep.join(map(str,paths))})
            assert result==(files/log).read_text(),result
        print("All 69 bindings, final kernel, 28 source cases and six actual relocation/writer checks passed.")
if __name__=="__main__":
    main()
