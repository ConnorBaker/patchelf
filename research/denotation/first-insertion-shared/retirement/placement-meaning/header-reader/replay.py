"""Run the ordinary preview and an ELF program reading a linker-declared byte."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p/"editor/tests").is_dir())
h = runpy.run_path(str(ROOT/"research/compact-editor/active-table-source/lld-first/readers/replay.py"))
run, request = h["run"], h["REQUEST"]
editor = ROOT/"editor/.lake/build/bin/patchelf-page-preview"
pin = "84afd1654"
native_sha = "b929868c47d86d20dd1f38e62c26192eb387b12c944dfdf5c2015c8a5f816fe2"
sdk = h["SDK"]/"lean"
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()


def origin(file, va):
    data = file.read_bytes()
    hdr, _, ps, _ = h["directory"](data)
    dyn, = [p for _,p in ps if p[0] == 2]
    owner, = [i for i,p in ps if p[0] == 1 and p[3] <= dyn[3] < p[3]+p[6]]
    assert hdr+owner*56 == 288
    offsets = set()
    for page in h["PAGES"]:
        loads = [p for _,p in ps if p[0] == 1 and p[6] and p[3]//page <= va//page <= (p[3]+p[6]-1)//page]
        p = loads[-1]
        assert p[1] & 4 and (p[5] == p[6] or va < p[3]+p[5])
        offsets.add(p[2]//page*page + va-p[3]//page*page)
    off, = offsets
    return off, data[off]


def check(w):
    assert digest(editor) == native_sha
    h["sources"](w)
    assert digest(w/"vexe-lld") == "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    shutil.copyfile(HERE/"main.c",w/"vexe.c")
    env = h["FIXED"] | {"LEAN_PATH":str(w)}
    def compile_editor(name):
        module = Path(*name.split("."))
        source, facet = module.with_suffix(".lean"), module.with_suffix(".olean")
        if (w/facet).exists():
            return
        text = run("git","-C",ROOT,"show",f"{pin}:editor/{source}").stdout.decode()
        for line in text.splitlines():
            if line.startswith("import Editor."):
                compile_editor(line.split()[1])
        (w/source).parent.mkdir(parents=True,exist_ok=True)
        (w/source).write_text(text)
        run(sdk,"-o",facet,source,env=env,cwd=w)
    compile_editor("Editor.FirstRunpath")
    cases = {"canonical":(0x200128,True), "adjacent":(0x200127,False), "neighbor":(0x20012f,False),
             "filesz":(0x200140,True), "alias":(0x220128,False)}
    results = {}
    for name,(va,changed) in cases.items():
        (w/"watch.S").write_text(f'.global watched\n.hidden watched\n.type watched,%object\n.set watched,{hex(va)}\n'
                                 '.size watched,1\n.section .note.GNU-stack,"",%progbits\n')
        build = "scratch/verdef-relocate/vexe-lld"
        run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map",
            "-o",build,"vexe.c","watch.S",cwd=w)
        src, dest = w/name, w/"out"
        shutil.copy2(w/build,src)
        sym, = [row for row in run("readelf","-Ws",src).stdout.splitlines() if row.split()[-1:] == [b"watched"]]
        assert sym.split()[1:] == [f"{va:016x}".encode(),b"1",b"OBJECT",b"LOCAL",b"HIDDEN",b"ABS",b"watched"]
        old, value = origin(src,va)
        def observe(file):
            proc = run(file,str(value),check=False)
            ans = origin(file,va)[1]
            assert (proc.returncode,proc.stdout,proc.stderr) == (int(ans != value),f"42 {ans}\n".encode(),b"")
            return ans
        assert observe(src) == value
        outputs = set()
        for inplace in (False,True):
            for printed in (False,True):
                shutil.copy2(src,dest)
                cmd = (["--print-rpath"] if printed else []) + ["--set-rpath",request]
                runmode = [dest] if inplace else ["--output",dest,src]
                result = run(editor,*cmd,*runmode)
                assert result.stdout == (b"\n" if printed else b"") and not result.stderr
                assert run(editor,"--print-rpath",dest).stdout == request.encode()+b"\n"
                new, after = origin(dest,va)
                assert observe(dest) == after and (after != value) == changed
                outputs.add((new,after,digest(dest)))
        (new,after,sha), = outputs
        run(sdk,"-DwarningAsError=true","--run",HERE/"Read.lean",src,dest,str(va),str(old),str(new),cwd=w,env=env)
        results[name] = dict(va=hex(va),source=digest(src),out=sha,offset_before=old,offset_after=new,
                             process_before=[42,value],process_after=[42,after],exit_after=int(changed))
    return dict(source=pin,native=native_sha,request=request,worlds=h["PAGES"],cases=results)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-independent-header-") as tmp:
        print(json.dumps(check(Path(tmp)),indent=2))
