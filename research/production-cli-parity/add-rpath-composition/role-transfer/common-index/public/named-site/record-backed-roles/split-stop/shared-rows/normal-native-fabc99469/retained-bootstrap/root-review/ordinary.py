"""Test normal Lean Main with a changed AArch64 entry encoding and two successive edits."""
import argparse
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

from compare import SOURCE, EXPECTED, rows, sha, run

def trial(lean, modules, main, original, bash, aliases=None, native=None):
    original_bytes = original.read_bytes()
    assert sha(original_bytes) == SOURCE
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    records = {}
    with tempfile.TemporaryDirectory(prefix="elf-main-") as td:
        work = Path(td)
        slot = work / "ld"
        guest = work / "guest"
        subprocess.run(["cc","-Wall","-Werror","-O2", Path(__file__).with_name("guest.c"),
                        "-o",guest,f"-Wl,--dynamic-linker,{slot}", f"-Wl,-rpath,{original.parent}"],check=True)
        shell = bytearray(bash.read_bytes())
        interp, = [r for _,r in rows(shell) if r[0] == 3]
        start, size = interp[2], interp[5]
        assert Path(os.fsdecode(bytes(shell[start:start+size]).split(b"\0")[0])).resolve() == original.resolve()
        payload = os.fsencode(slot) + b"\0"
        assert len(payload) <= size
        shell[start:start+size] = payload.ljust(size,b"\0")
        bashfile = work / "bash"
        bashfile.write_bytes(shell)
        bashfile.chmod(0o755)

        def observe(file):
            data = file.read_bytes()
            slot.write_bytes(data)
            slot.chmod(0o755)
            words = ["--noprofile","--norc","-c","exit 43"]
            explicit = run([slot,bashfile,*words])
            kernel = run([bashfile,*words])
            probe = run([guest])
            return dict(sha256=sha(data),bash=[explicit.returncode,kernel.returncode],
                        guest=probe.returncode,readers=probe.stdout.splitlines())

        def add(label, source, arg, refusal=False):
            dest = work / (label + ".out")
            if refusal:
                dest.write_bytes(b"existing destination\n")
                dest.chmod(0o640)
                st = dest.stat()
            before = observe(source)
            command = [native] if native else [lean,"--run",main]
            args = [*command,"--add-rpath",arg,"--output",dest,source]
            env = {"PATH":os.defpath,"LC_ALL":"C"}
            if modules:
                env["LEAN_PATH"] = os.fspath(modules)
            process = subprocess.run(args, env=env,
                                     capture_output=True,text=True,timeout=45)
            rec = dict(operand=arg,source=before,command=process.returncode,stderr=process.stderr.strip())
            if refusal and process.returncode:
                now = dest.stat()
                rec["unchanged_destination"] = (st.st_ino,st.st_mtime_ns,st.st_mode) == (now.st_ino,now.st_mtime_ns,now.st_mode) and dest.read_bytes() == b"existing destination\n"
            if not process.returncode:
                rec["output"] = observe(dest)
            assert before["sha256"] == sha(source.read_bytes())
            records[label] = rec
            return dest

        first = add("ordinary", original, EXPECTED)
        add("repeated",first,"$ORIGIN/plugins")
        stripped = work / "stripped"
        subprocess.run(["objcopy","--strip-all",original,stripped],check=True)
        add("stripped",stripped,EXPECTED)
        asm = work / "mov.s"
        obj = work / "mov.o"
        blob = work / "mov.bin"
        asm.write_text(".text\nmov x29,xzr\n")
        subprocess.run(["as",asm,"-o",obj],check=True)
        subprocess.run(["objcopy","-O","binary","-j",".text",obj,blob],check=True)
        replacement = blob.read_bytes()
        entry = int.from_bytes(original_bytes[24:32],"little")
        load, = [r for _,r in rows(original_bytes) if r[0]==1 and r[1]&1 and r[3]<=entry and entry+8<=r[3]+r[5]]
        pos = load[2]+entry-load[3]+4
        assert original_bytes[pos:pos+4].hex()=="1d0080d2" and replacement.hex()=="fd031faa"
        alt = work / "alternate"
        alt.write_bytes(original_bytes[:pos] + replacement + original_bytes[pos+4:])
        add("alternate",alt,EXPECTED)
        fixtures = json.loads((Path(__file__).resolve().parents[1]/"routing-fixtures.json").read_text())
        for name in ("alias-one","adjacent-control-one","equal-owner"):
            desc = fixtures[name]
            image = bytearray(original_bytes)
            for pos, encoded in desc["edits"]:
                changed = bytes.fromhex(encoded)
                image[pos:pos+len(changed)] = changed
            assert sha(image) == desc["sha"]
            if aliases is not None:
                assert image == (aliases/name).read_bytes()
            file = work / name
            file.write_bytes(image)
            add(name,file,EXPECTED,refusal=name=="alias-one")
    return records

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    native_mode = sys.argv[1:2] == ["native"]
    if native_mode:
        p.add_argument("mode", choices=["native"])
        p.add_argument("native",type=Path)
        p.set_defaults(lean=None,modules=None,main=None)
    else:
        for arg in ("lean","modules","main"):
            p.add_argument(arg,type=Path)
    for arg in ("original","bash"):
        p.add_argument(arg,type=Path)
    p.add_argument("aliases",type=Path,nargs="?")
    args = vars(p.parse_args())
    args.pop("mode",None)
    print(json.dumps(trial(**args),indent=2))
