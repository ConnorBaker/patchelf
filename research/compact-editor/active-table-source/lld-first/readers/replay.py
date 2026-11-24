"""Realize a shared initializer word and RUNPATH index on the original LLD package."""
import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "lld-startup"
sys.path.insert(0, str(BASE))
from geometry import DYN, PAGES, directory, reserve
from replay import FIXED, LEAN, REPO, REQUEST, SHA, run, versions
from geometry import GNU_RELRO

SDK = Path(os.environ.get("LEAN_SDK_BIN", "/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"))
SOURCE = "392703b1941fe471ac03553830d08214620cf00a"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def image(data):
    _, _, ps, ss = directory(data)
    dynamic, = [p for _, p in ps if p[0] == 2]
    relro, = [p for _, p in ps if p[0] == GNU_RELRO]
    def file(va, n):
        owner, = [p for _, p in ps if p[0] == 1 and p[3] <= va and va+n <= p[3]+p[5]]
        start = owner[2]+va-owner[3]
        return data[start:start+n]
    words = []
    for row in DYN.iter_unpack(file(dynamic[3], dynamic[5])):
        if row[0] == 0: break
        words.append(row)
    tags = dict(words)
    pool = file(tags[5], tags[10])
    linked, = [s for _, s in ss if s[1] == 6]
    tab = ss[linked[6]][1]
    assert file(dynamic[3], dynamic[5]) == data[linked[4]:linked[4]+linked[5]]
    assert pool == data[tab[4]:tab[4]+tab[5]]
    debug, = [dynamic[3]+16*i+8 for i, row in enumerate(words) if row[0] == 21]
    slot = (dynamic[3]+8 if words[0][0] == 29 else None)
    permissions = [[q, relro[3]//q*q, (relro[3]+relro[6])//q*q] for q in PAGES]
    return tags, pool, debug, slot, permissions, file


def observe(exe, src, run_env):
    result = run(exe, env=run_env)
    assert result.stdout == b"42"
    live = {k:int(v) for k,v in re.findall(r"([a-z_]+)=(\d+)",result.stderr.decode())}
    assert live["value"] == 42 and live["live"] == 1
    assert live["page"] == 4096 and live["writable"] == live["old_writable"] == 0
    assert live["debug"] == src[2] and live["same_debug"] == 1
    assert live["active_init"] == struct.unpack("<Q",src[-1](src[0][25],8))[0]
    assert live["active_fini"] == struct.unpack("<Q",src[-1](src[0][26],8))[0]
    return live


def sources(tmp):
    script = run("git","-C",REPO,"show",SHA+":tests/verdef-relocate.sh").stdout.decode()
    for f,c in re.findall(r'''cat > "\$\{SCRATCH\}/([^"]+)" <<'EOF'\n(.*?)\nEOF''',script,re.S):
        (tmp/f).write_text(c+"\n")
    sub = Path("scratch/verdef-relocate")
    (tmp/sub).mkdir(parents=True)
    for f in ("vexe.map","vexe.c"):
        (tmp/sub/f).write_bytes((tmp/f).read_bytes())
    for out, prefix in ((Path("vexe"),Path(".")), (sub/"vexe-lld",sub)):
        run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic",
            "-Wl,--version-script="+str(prefix/"vexe.map"),"-o",out,prefix/"vexe.c",cwd=tmp)
    (tmp/"vexe-lld").write_bytes((tmp/sub/"vexe-lld").read_bytes())
    (tmp/"vexe-lld").chmod(0o755)
    for source in [BASE/"live.c", HERE/"arrays.c"]:
        run("cc","-Wall","-Wextra","-Werror","-fPIC","-shared",source,"-ldl","-o",tmp/(source.stem+".so"))


def prepare(src, index, work, lean_run, native):
    shifted, prepared = work/"shifted", work/"prepared"
    shifted.write_bytes(reserve(src,True))
    run(*lean_run,shifted,str(index),REQUEST,prepared,env=native)
    return prepared


def qualify(tmp, name, adjustment, lean_run, native):
    source = tmp/name
    src = source.read_bytes()
    expected_source = {
        "vexe": "fe6d137fe2fd0610c3f2a41b5640d980c65cc21a1765ba65ed4cb6c38c2b1ae1",
        "vexe-lld": "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed",
    }
    assert sha(src) == expected_source[name]
    initial = image(src)
    tags, orig, debug, _, perms, read = initial
    path = REQUEST.encode()
    wanted, = struct.unpack("<Q",read(tags[25],8))
    index = wanted+adjustment
    case = tmp/(name+str(adjustment))
    case.mkdir()
    prepared = prepare(src,index,case,lean_run,native)
    dest = case/"result"
    expected = orig+bytes(index-len(orig))+path+b"\0"
    assert image(prepared.read_bytes())[1] == expected
    live_env = FIXED | {"LD_PRELOAD":str(tmp/"live.so")+":"+str(tmp/"arrays.so"),
                        "ORIGINAL_DEBUG_SLOT":str(debug), "ORIGINAL_INIT_SLOT":str(tags[25]),
                        "ORIGINAL_FINI_SLOT":str(tags[26])}
    before = observe(source,initial,live_env)
    assert before["fixed_init"] == before["active_init"] and before["fixed_fini"] == before["active_fini"]
    assert run(LEAN,"--print-rpath",source).stdout == run(LEAN,"--print-rpath",prepared).stdout == b"\n"
    dest.write_bytes(b"original destination")
    refusal = run(LEAN,"--set-rpath",REQUEST,"--output",dest,source,check=False)
    assert refusal.returncode == 1 and b"no suitable startup DYNAMIC mapping" in refusal.stderr
    assert dest.read_bytes() == b"original destination"
    outputs = []
    for print_before in (False,True):
        args = ["--print-rpath"] if print_before else []
        done = run(LEAN,*args,"--set-rpath",REQUEST,"--output",dest,prepared)
        assert done.stdout == (b"\n" if print_before else b"") and not done.stderr
        outputs.append(dest.read_bytes())
    assert outputs[0] == outputs[1]
    inplace = case / "inplace"
    inplace.write_bytes(prepared.read_bytes())
    quiet = run(LEAN,"--set-rpath",REQUEST,inplace)
    assert not quiet.stdout and not quiet.stderr and inplace.read_bytes() == outputs[0]
    assert run(LEAN,"--print-rpath",dest).stdout == path+b"\n"
    out_tags, pool, active_debug, slot, after_perms, _ = image(outputs[0])
    assert list(out_tags) == [29, *tags] and out_tags[1] == tags[1]
    assert after_perms == perms and active_debug == debug and slot == tags[25]
    assert pool == expected and out_tags[29] == index and pool[index:] == path+b"\0"
    assert versions(dest) == versions(source)
    dest.chmod(0o755)
    readings = observe(dest,initial,live_env)
    assert readings["fixed_init"] == index
    assert (readings["fixed_init"] == readings["active_init"]) == (adjustment == 0)
    assert readings["fixed_fini"] == 29 and readings["fixed_fini"] != readings["active_fini"]
    return {"source_sha256":sha(src),"source_size":len(src),"size":len(outputs[0]),
            "output_sha256":sha(outputs[0]),"pool_size":len(pool),"pool_index":index,
            "original_pool_size":len(orig),"VERSION_DEF":versions(dest),"relro":perms,
            "source_readings":before,"final_readings":readings}


def on_script_operand(args):
    assert len(args) == 3 and args[:2] == ["--set-rpath",REQUEST]
    file = Path(args[-1])
    before = file.read_bytes()
    selected = run(LEAN,*args,check=False)
    if selected.returncode == 0:
        return
    assert file.read_bytes() == before and file.name == "vexe-lld"
    assert sha(before) == "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    source = image(before)
    index, = struct.unpack("<Q",source[-1](source[0][25],8))
    with tempfile.TemporaryDirectory(prefix="patchelf-index-script-") as w:
        step = prepare(before,index,Path(w),[SDK/"lean","-DwarningAsError=true","--run",HERE/"Pool.lean"],os.environ)
        run(LEAN,*args[:2],step)
        file.write_bytes(step.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frozen-proofs",type=Path,help="Previously built proof package from the pinned release")
    args = parser.parse_args()
    assert sha(LEAN.read_bytes()) == "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
    env = os.environ | {"PATH":str(SDK)+":"+os.environ["PATH"]}
    with tempfile.TemporaryDirectory(prefix="patchelf-both-reads-") as w:
        tmp = Path(w)
        sources(tmp)
        proofs = args.frozen_proofs
        if proofs is None:
            import io, tarfile
            archive = run("git","-C",REPO,"archive",SOURCE,"editor").stdout
            with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
                tar.extractall(tmp,filter="data")
            proofs = tmp/"editor/proofs"
            dep = proofs/".lake/packages/batteries"
            dep.parent.mkdir(parents=True)
            run("git","clone","-q","--shared",REPO/"editor/proofs/.lake/packages/batteries",dep)
            run("git","-C",dep,"checkout","-q","--detach",json.loads((proofs/"lake-manifest.json").read_text())["packages"][0]["rev"])
            run("lake","build","+Editor.Dynamic","+Batteries.Tactic.OpenPrivate",cwd=proofs,env=env)
        env["LEAN_PATH"] = run("lake","env","printenv","LEAN_PATH",cwd=proofs,env=env).stdout.decode().strip()
        program = ["lean","-DwarningAsError=true","--run",HERE/"Pool.lean"]
        results = {name:{str(a):qualify(tmp,name,a,program,env) for a in (-1,0,1)} for name in ("vexe-lld","vexe")}
        script = tmp/"verdef-relocate.sh"
        script.write_bytes(run("git","-C",REPO,"show",SHA+":tests/verdef-relocate.sh").stdout)
        script.chmod(0o755)
        adapter = tmp/"case-editor"
        adapter.write_text("#!/usr/bin/python3 -B\nimport runpy,sys\nrunpy.run_path("+repr(str(HERE/"replay.py"))+")['on_script_operand'](sys.argv[1:])\n")
        adapter.chmod(0o755)
        official = run(script,cwd=tmp,env=FIXED|{"PATCHELF":str(adapter),"LEAN_PATH":env["LEAN_PATH"]},check=False)
        assert official.returncode == 77 and b"linker 'lld': .gnu.version_d not relocated" in official.stdout, (official.stdout,official.stderr)
        print(json.dumps({"official":{"status":official.returncode,"stdout":official.stdout.decode().splitlines()},"source":SOURCE,"upstream":SHA,"selected_native":sha(LEAN.read_bytes()),"cases":results},sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
