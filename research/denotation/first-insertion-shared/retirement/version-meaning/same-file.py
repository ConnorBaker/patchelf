"""Read version, path and debugger across one ordinary edit on the upstream LLD executable."""
import json
import re
import runpy
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
v = runpy.run_path(str(HERE / "replay.py"))
h, run, sha, root = [v[k] for k in ("h", "run", "sha", "ROOT")]
first = root / "research/denotation/first-runpath"
joint = runpy.run_path(str(first / "joint/roots/check.py"))
up = json.loads((HERE / "result.json").read_text())
receipt = json.loads((first / "joint/receipt.json").read_text())


def check(w, native, env):
    assert sha(native) == joint["pin"]["native"] and sha(w/"upstream") == up["upstream_native"]
    src = w/"vexe-lld"
    assert sha(src) == receipt["original"]
    original = src.read_bytes()
    tags, _, debug, *_ = h["image"](original)
    table, = [p[3] for _,p in h["directory"](original)[2] if p[0] == 2]
    compiled, = re.findall(rb"^\s*\d+: ([0-9a-f]+)\s+\d+\s+\S+\s+\S+\s+\S+\s+\S+\s+_DYNAMIC$",
                           run("readelf", "-sW", src).stdout, re.M)
    assert int(compiled,16) == table
    probes = [first/"bounded.c", v["prior"]/"version-package/version-reader.c", HERE.parent/"lld/old-debug.c"]
    for p in probes:
        run("cc","-Wall","-Werror","-shared","-fPIC",p,"-ldl","-o",w/(p.stem+".so"))
    runtime = h["FIXED"] | {"ORIGINAL_DYNAMIC_ROOT":str(table), "ORIGINAL_DEBUG_SLOT":str(debug),
                             "ORIGINAL_INIT_SLOT":str(tags[25]), "LD_PRELOAD":":".join(
                                 str(w/name) for name in ["bounded.so","live.so","version-reader.so","old-debug.so"])}
    files = {"vexe-lld":src}
    for name, editor, digest in [("callback",native,receipt["emitted"]),
                                 ("upstream-edited",w/"upstream",up["cases"]["upstream-edited"]["sha256"])]:
        file = w/name
        shutil.copy2(src,file)
        run(editor,"--set-rpath",h["REQUEST"],file)
        assert sha(file) == digest
        files[name] = file
    selected = root/"editor/.lake/build/bin/patchelf"
    selected_sha = "6d44a4884820132daff20cdde1b2fe2c67951884a3ce9f557ade465aef28e933"
    assert sha(selected) == selected_sha
    copy = w/"selected"
    shutil.copy2(src,copy)
    cmd = run(selected,"--set-rpath",h["REQUEST"],copy,check=False)
    assert cmd.returncode == 1 and sha(copy) == sha(src)
    cases = {}
    for name,file in files.items():
        data = file.read_bytes()
        _,_,ps,ss = h["directory"](data)
        allocated = [s for _,s in ss if s[2]&2]
        for s in allocated:
            assert s[8] in (0,1) or (s[8] & (s[8]-1) == 0 and s[3]%s[8] == 0)
            if s[1] != 8:
                assert s[4]+s[5] <= len(data)
        verdef, = [s for s in allocated if s[1] == 0x6ffffffd]
        addr = h["versions"](file)
        assert addr == verdef[3]
        load, = [p for _,p in ps if p[0]==1 and p[3]<=addr and addr+verdef[5]<=p[3]+p[5]]
        assert load[2]+addr-load[3] == verdef[4]
        fini, = [s for s in allocated if s[1] == 15]
        dyn, = [p for _,p in ps if p[0]==2]
        expected = b"" if name=="vexe-lld" else h["REQUEST"].encode()
        assert run(native,"--print-rpath",file).stdout == expected+b"\n"
        guest = run(file,env=runtime)
        msg = guest.stderr.decode()
        assert guest.stdout == b"42" and "exported_api@MYAPP_1.0=42" in msg
        bounded, = re.findall(r"bounded path \[(.*?)\]",msg)
        live = {k:int(val) for k,val in re.findall(r"([a-z_]+)=(\d+)",msg)}
        assert live["value"] == 42 and live["live"] == 1
        assert (bounded == h["REQUEST"]) == (name=="callback")
        assert (live["debug"]==debug) == bool(live["same_debug"]) == (name!="upstream-edited")
        assert live["retired_marker"] == int(name=="upstream-edited")
        cases[name] = dict(bytes=len(data),sha256=sha(file),verdef_address=addr,verdef_bytes=verdef[5],
                           allocated_sections_checked=len(allocated),fini_va_alignment_size=[fini[i] for i in (3,8,5)],
                           active_root=dyn[3],printed_requested_path=bool(expected),bounded_at_original=bounded,
                           lookup_1_0=42,lookup_2_0="absent",program_output=guest.stdout.decode(),**live)
    shutil.copyfile(HERE/"SameFile.lean",w/"SameFile.lean")
    lean = subprocess.check_output(["lean","-DwarningAsError=true","SameFile.lean"],cwd=w,env=env,text=True)
    answers=[line.split() for line in lean.splitlines()]
    assert [a[0] for a in answers]==list(files)
    assert len({tuple(a[1:-1]) for a in answers})==1
    for file,*_,addr in answers: assert cases[file]["verdef_address"]==int(addr)
    return dict(original_table=table,original_debug=debug,request=h["REQUEST"],upstream=up["upstream_native"],
                callback=sha(native),selected=selected_sha,selected_error=cmd.stderr.decode().strip(),
                cases=cases,lean=lean.splitlines())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="lld-same-file-") as scratch:
        w=Path(scratch)
        h["sources"](w)
        n=joint["package"]["build_pinned"](w,joint["pin"]["source"])
        for name in ("elf.h","patchelf.h","patchelf.cc"):
            (w/name).write_bytes(run("git","-C",root,"show",h["SHA"]+":src/"+name).stdout)
        run("c++","-std=c++17","-O1","patchelf.cc","-o","upstream",cwd=w)
        v["compare"].RELEASE=v["RELEASE"]
        env,_=v["compare"].compile_reader(w)
        shutil.copyfile(first/"contract/Definition.lean",w/"Definition.lean")
        subprocess.run(["lean","-DwarningAsError=true","-o","Definition.olean","Definition.lean"],check=True,cwd=w,env=env)
        print(json.dumps(check(w,n,env),indent=2))
