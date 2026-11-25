"""Execute original-file certificates and their public argv on fully linked ELF files."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
fixed = runpy.run_path(str(RESEARCH/"replay.py"))
tools = fixed["suite"]
src, call, sha, env = fixed["fixture"], tools["call"], tools["sha"], tools["ENV"]


def sources(work):
    src["sources"](work)
    build = Path("scratch/verdef-relocate/vexe-lld")
    cases = {"stock": work/"vexe-lld"}
    fields = {"canonical": (0x200128,1), "filesz": (0x200140,1), "alias": (0x220128,1),
              "count": (0x200038,1), "phoff": (0x200022,1), "pair": (0x200128,8)}
    for name, (address, size) in fields.items():
        syms = {"watched": (address,size)}
        if name == "pair":
            syms["second"] = (0x200038,1)
        assembly = "".join(f".global {sym}\n.hidden {sym}\n.type {sym},%object\n.set {sym},{addr:#x}\n"
                           f".size {sym},{length}\n" for sym,(addr,length) in syms.items())
        (work/"watch.S").write_text(assembly+'.section .note.GNU-stack,"",%progbits\n')
        shutil.copyfile(HERE/"pair.c" if name=="pair" else RESEARCH/"header-reader/main.c",work/"vexe.c")
        src["run"]("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map",
             "-o",build,"vexe.c","watch.S",cwd=work)
        target = work/name
        shutil.copy2(work/build,target)
        cases[name] = target
    return cases


def check(editor,work,split):
    original = sources(work)
    exe = editor/".lake/build/bin/patchelf"
    known = json.loads((RESEARCH/"header-reader/receipt.json").read_text())["cases"]
    for name in ("canonical","filesz","alias"):
        assert sha(original[name]) == known[name]["source"]
    selected = {}
    corpus = work/"cases"
    corpus.mkdir()
    for name,file in original.items():
        for length in (205,8192):
            for force,page in ((False,None),(True,"4096")):
                d = corpus/f"{name}-{length}-{int(force)}"
                d.mkdir()
                shutil.copy2(file,d/"original")
                path = src["REQUEST"] if length == 205 else "/"+"r"*(length-1)
                assert len(path)==length
                (d/"path").write_text(path)
                if force: (d/"force").touch()
                if page: (d/"page").write_text(page)
                allowed = name!="pair" if length==205 else split and name not in ("count","phoff","pair")
                selected[d] = file, path, force, page, allowed
    call("lake","env","lean",RESEARCH/"observed-writes/Offers.lean",cwd=editor/"proofs",
         env=env|{"CASES":str(corpus)})
    records = {}
    for d,(file,path,force,page,allowed) in selected.items():
        offer = d/"offer"
        refused = (d/"refusal").exists()
        assert offer.exists() == allowed and refused != allowed,(d.name,offer.exists(),refused,allowed)
        before = subprocess.check_output([file]).decode().strip()
        inp = sha(file)
        args = (["--force-rpath"] if force else [])+(["--page-size",page] if page else [])+["--set-rpath",path]
        for printBefore in (False,True):
            target = d/"app"; shutil.copy2(file,target)
            a = (["--print-rpath"] if printBefore else [])+args+([] if printBefore else ["--print-rpath"])
            cmd = subprocess.run([exe,*a,"app"],cwd=d,capture_output=True)
            assert cmd.stdout==b"\n" and cmd.returncode==int(not allowed),(d.name,cmd)
            assert cmd.stderr==(b"" if allowed else b"patchelf: no suitable startup DYNAMIC mapping\n")
            assert sha(target)==(sha(offer) if allowed else inp)
            assert subprocess.check_output([target]).decode().strip()==before
        records[d.name] = dict(source=inp,initial=before,offer=sha(offer) if allowed else None,refusal=refused)
    return records


if __name__ == "__main__":
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument("editor",type=Path)
    p.add_argument("--split",action="store_true")
    args=p.parse_args()
    with TemporaryDirectory(prefix="patchelf-release-public-") as temp:
        print(json.dumps(check(args.editor.resolve(),Path(temp),args.split),indent=2,sort_keys=True))
