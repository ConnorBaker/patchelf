"""Compare a pinned C++ editor, the selected Lean editor and the proposed classifier."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

bins = list(map(lambda p: Path(p).resolve(), sys.argv[1:]))
assert len(bins) == 3
env = {k:v for k,v in os.environ.items() if k not in {"PATCHELF_DEBUG","LD_LIBRARY_PATH","LD_PRELOAD"}}
env["LC_ALL"] = "C"


def run(*args, check=False):
    return subprocess.run(args, cwd=d, env=env, capture_output=True, text=True, check=check)


with tempfile.TemporaryDirectory(prefix="gnu-package-diagnostics-") as root:
    d = Path(root)
    (d/"provider.c").write_text("int answer(void){return ID;}\n")
    (d/"client.c").write_text("#include <stdio.h>\nextern int answer(void);int main(void){printf(\"%d\\n\",answer());return 0;}\n")
    for loc,ident in [("a",11),("b",29)]:
        (d/loc).mkdir()
        run("gcc","-shared","-fPIC",f"-DID={ident}","provider.c","-Wl,-soname,libanswer.so",
            "-o",f"{loc}/libanswer.so",check=True)
    run("gcc","-c","-DID=11","provider.c","-o","provider.o",check=True)
    run("ar","crsD","libanswer.a","provider.o",check=True)
    run("ar","crsD","empty.a",check=True)
    run("gcc","-c","client.c","-o","client.o",check=True)
    assert "REL (Relocatable file)" in run("readelf","-hW","provider.o",check=True).stdout
    assert run("ar","t","libanswer.a",check=True).stdout=="provider.o\n" and run("ar","t","empty.a",check=True).stdout==""
    for flag,name in [("-pie","pie"),("-no-pie","exec")]:
        run("gcc",flag,"client.o","-La","-lanswer","-Wl,-rpath,$ORIGIN/a","-o",name,check=True)
    for file,prefix in [("short.ld",""),("long.ld","/* This normal GNU linker script selects the archive containing the package provider. */\n")]:
        (d/file).write_text(prefix+"INPUT(libanswer.a)\n")
        run("gcc","client.o",file,"-o","linked",check=True)
        assert run("./linked",check=True).stdout == "11\n"
    samples = [("provider.o","wrong ELF type"),("libanswer.a","not an ELF executable"),
               ("empty.a","missing ELF header"),("short.ld","missing ELF header"),
               ("long.ld","not an ELF executable")]
    for idx,editor in enumerate(bins):
        role = ["upstream","selected","proposal"][idx]
        cmds = [["--print-rpath"],["--print-os-abi"],["--print-rpath","--set-rpath","$ORIGIN/b"],
                ["--print-os-abi","--set-os-abi","Linux"]]
        for file,expected in samples:
            original = (d/file).read_bytes()
            for args in cmds:
                out=d/"destination"
                out.write_bytes(b"untouched")
                out.chmod(0o640)
                p=run(editor,*args,"--output",out,file)
                message = ("expected an executable or shared object" if file=="provider.o" else "invalid ELF identification") if idx==1 else expected
                assert (p.returncode,p.stdout,p.stderr)==(1,"",f"patchelf: {message}\n"),(args,file,p)
                assert out.read_bytes()==b"untouched" and out.stat().st_mode & 0o777 == 0o640 and (d/file).read_bytes()==original
            print(role,file,len(original),message)
        for name in ["pie","exec"]:
            out=d/"relocated"
            out.unlink(missing_ok=True)
            assert run("./"+name,check=True).stdout=="11\n"
            result=run(editor,"--print-rpath","--set-rpath","$ORIGIN/b","--output",out,name,check=True)
            assert result.stdout=="$ORIGIN/a\n" and run(editor,"--print-rpath",out,check=True).stdout=="$ORIGIN/b\n"
            assert run(out,check=True).stdout=="29\n"
        for name in ["pie","exec","a/libanswer.so"]:
            orig=(d/name).read_bytes()
            out=d/"abi"
            p=run(editor,"--print-os-abi","--set-os-abi","Linux","--output",out,name,check=True)
            assert p.stdout=="System V\n" and run(editor,"--print-os-abi",out,check=True).stdout=="Linux\n"
            assert out.read_bytes() == orig[:7]+bytes([3])+orig[8:]
        # The first file finishes before the independently valid archive is opened.
        first=d/"first"; third=d/"third"
        shutil.copy2(d/"pie",first); shutil.copy2(d/"pie",third)
        p=run(editor,"--print-os-abi","--set-os-abi","Linux",first,"libanswer.a",third)
        msg = "invalid ELF identification" if idx==1 else "not an ELF executable"
        assert (p.returncode,p.stdout,p.stderr)==(1,"System V\n","patchelf: "+msg+"\n")
        assert first.read_bytes()[7]==3 and third.read_bytes()==(d/"pie").read_bytes()
        dest=d/"global"; dest.write_bytes(b"untouched")
        p=run(editor,"--print-os-abi","--output",dest,"missing-file","provider.o")
        assert (p.returncode,p.stdout,p.stderr)==(1,"","patchelf: --output option only allowed with single input file\n")
        assert dest.read_bytes()==b"untouched"
        wrong = "expected an executable or shared object" if idx==1 else "wrong ELF type"
        for args,prefix in [
                (["--debug","--print-os-abi"], "patching ELF file 'provider.o'\n"),
                (["--debug","--print-rpath"], ""),
                (["--set-os-abi","INVALID","--print-os-abi"], "")]:
            p=run(editor,*args,"provider.o")
            assert (p.returncode,p.stdout,p.stderr)==(1,"",prefix+"patchelf: "+wrong+"\n")
        p=run(editor,"--set-rpath","/x","--add-rpath","/y","missing-file")
        assert (p.returncode,p.stdout,p.stderr)==(1,"","patchelf: --set-rpath option not allowed with --add-rpath\n")
        print(role,"RUNPATH 11→29 (ET_EXEC and PIE); OSABI 0→3 (ET_EXEC, PIE and DSO); ordered file and global refusal")
