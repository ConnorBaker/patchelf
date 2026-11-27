"""Price one real elaboration command in the ordinary legacy native, with a phase bridge control."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def evidence(base, candidate, fixture):
    sdk = (candidate/"batteries/.lake/build/lib/lean")
    paths = [base/"theory/.lake/build/lib/lean",base/"editor/.lake/build/lib/lean",sdk]
    response = (base/"theory/.lake/build/bin/patchelf-theory.rsp").read_text().splitlines()
    assert "ReplacementCmd.c.o.export" in response[0]
    opened = candidate/"batteries/.lake/build/ir/Batteries/Tactic/OpenPrivate.c.o.export"
    src = (base/"theory/ReplacementCmd.lean").read_text()
    arms = {}
    with TemporaryDirectory(prefix="elf-meta-argv-") as tmp:
        root = Path(tmp)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[root,*paths])))
        def run(*args,**kw):
            return subprocess.run(args,cwd=root,env=env,check=True,**kw)
        def compile(mod):
            run("lean","-o",mod+".olean","-c",mod+".c",mod+".lean")
            run("leanc","-O3","-Dlean_run_main=editor_run_bytes","-c",mod+".c","-o",mod+".o")
        def invalid(text):
            f = root/"Visibility.lean"
            f.write_text(text)
            r = subprocess.run(["lean",f],cwd=root,env=env,capture_output=True,text=True)
            assert r.returncode
            return r.stdout.strip().split("error: ",1)[-1].splitlines()[0]
        arms["legacy_meta_error"] = invalid("import Editor.ResolutionView\nmeta import Batteries.Tactic.OpenPrivate\n")
        arms["module_dependency_error"] = invalid("module\npublic import Editor.ResolutionView\npublic meta import Batteries.Tactic.OpenPrivate\n")
        (root/"MetaPrivate.lean").write_text("module\npublic meta import Batteries.Tactic.OpenPrivate\n")
        compile("MetaPrivate")
        for name,imports,extra in [
            ("plain","",[]),
            ("direct","import Batteries.Tactic.OpenPrivate\n",[opened]),
            ("bridge","import MetaPrivate\n",[root/"MetaPrivate.o",opened]),
        ]:
            marker = "private abbrev Bytes"
            use = "open private originAt from Editor.ResolutionView\n\n" if imports else ""
            (root/"ReplacementCmd.lean").write_text(imports+src.replace(marker,use+marker))
            compile("ReplacementCmd")
            rsp = root/"probe.rsp"
            rsp.write_text("\n".join(['"'+str(o)+'"' for o in [root/"ReplacementCmd.o",*extra]]+response[1:])+"\n")
            exe = root/"ordinary"
            run("clang","-o",exe,"@"+str(rsp))
            size = run("size",exe,capture_output=True,text=True).stdout.splitlines()[1].split()
            out = run(exe,"--print-rpath",fixture,capture_output=True).stdout
            assert out == subprocess.check_output([base/"theory/.lake/build/bin/patchelf-theory","--print-rpath",fixture])
            arms[name] = dict(bytes=exe.stat().st_size,text=int(size[0]),data=int(size[1]),bss=int(size[2]))
    return arms


if __name__ == "__main__":
    import sys
    print(json.dumps(evidence(*map(Path,sys.argv[1:])),indent=2))
