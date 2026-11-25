"""Compare the ordinary first PATH commands and read the written programs in glibc."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
from tempfile import TemporaryDirectory

from build import HERE, JOINT, ROOT, SELECTED, build, run, v

h, sha = v["h"], v["sha"]
cost = runpy.run_path(str(HERE.parents[1] / "selected/shared/aligned.py"))["p"]["h"]["cost"]
prior = json.loads((HERE.parent / "same-file.json").read_text())


def make_files(work):
    h["sources"](work)
    sub = Path("scratch/verdef-relocate")
    base = ["cc","-O0","-no-pie","-fno-pie","-fuse-ld=bfd","-rdynamic"]
    sources = {"lld":work / "vexe-lld"}
    for n in (0,1,4):
        name = f"gnu-{n}"
        run(*base,f"-Wl,--spare-dynamic-tags={n}","-Wl,--version-script="+str(sub / "vexe.map"),
            "-o",name,sub / "vexe.c",cwd=work)
        sources[name] = work / name
    script = (work / sub / "vexe.map").read_text()
    assert script.count("global:") == 1
    (work / "subscribed.map").write_text(script.replace("global:", "global: subscribed_tag;"))
    for name in ["subscribed.s","subscribed.c","subscribed.ld"]:
        shutil.copyfile(HERE / name,work / name)
    run(*base,"-Wl,--spare-dynamic-tags=2","-Wl,--version-script=subscribed.map","-Wl,-T,subscribed.ld",
        "-o","gnu-subscriber",sub / "vexe.c","subscribed.c","subscribed.s",cwd=work)
    sources["gnu-subscriber"] = work / "gnu-subscriber"
    for f in (JOINT.parent / "bounded.c",v["prior"] / "version-package/version-reader.c",HERE.parents[1] / "lld/old-debug.c"):
        run("cc","-Wall","-Werror","-shared","-fPIC",f,"-ldl","-o",work / (f.stem+".so"))
    return sources


def view(file):
    raw = file.read_bytes()
    tags,_,debug,_,_,mapped = h["image"](raw)
    _,_,ps,sections = h["directory"](raw)
    dyn, = [p for _,p in ps if p[0] == 2]
    ver, = [s for _,s in sections if s[1] == 0x6ffffffd]
    assert ver[3] == tags[0x6ffffffc]
    rows = list(h["DYN"].iter_unpack(raw[dyn[2]:dyn[2]+dyn[5]]))
    stop = next(i for i,(tag,_) in enumerate(rows) if tag == 0)
    load, = [p for _,p in ps if p[0] == 1 and p[2]<=dyn[2] and dyn[2]+dyn[5]<=p[2]+p[5]]
    relro, = [p for _,p in ps if p[0] == 0x6474e552]
    prior = tags[26]-8
    init_word = tags[25]<=prior and prior+8<=tags[25]+tags[27]
    geometry = dict(load_va=load[3],load_mem=load[6],relro_va=relro[3],relro_mem=relro[6],array_va=tags[26],
                    fini_starts_load=tags[26]==load[3],preceding_fini_word_is_init=init_word,
                    preceding_init_pointer=int.from_bytes(mapped(prior,8),"little") if init_word else None)
    return dict(sha256=sha(file),bytes=len(raw),table=dyn[3],debug=debug,verdef=ver[3],init=tags[25],geometry=geometry,
                fini=tags.get(13),array_bytes=tags[28],spare=len(rows)-stop-1,
                path_tags=[tag for tag,val in rows[:stop] if tag in (15,29)])


def original_sections(src, out):
    before,after = src.read_bytes(),out.read_bytes()
    sections = h["directory"](before)[3]
    names = sections[struct.unpack_from("<H",before,62)[0]][1]
    observations = {}
    for _,s in sections:
        at = names[4] + s[0]
        name = before[at:before.index(b"\0",at)].decode()
        if name in (".dynamic",".dynstr"):
            first,last=s[4],s[4]+s[5]
            observations[name] = before[first:last] == after[first:last]
    assert len(observations) == 2
    return observations


def consume(file, original, work, bounded, watched):
    probes = ["version-reader.so","live.so","old-debug.so"]
    if bounded: probes.append("bounded.so")
    env = h["FIXED"] | {"LD_PRELOAD":":".join(str(work / name) for name in probes),
          "ORIGINAL_INIT_SLOT":str(original["init"]),"ORIGINAL_DEBUG_SLOT":str(original["debug"]),
          "ORIGINAL_DYNAMIC_ROOT":str(original["table"])}
    proc = run(file,env=env)
    msg = proc.stderr.decode()
    assert proc.stdout == b"42" and "exported_api@MYAPP_1.0=42" in msg
    nums = {k:int(val) for k,val in re.findall(r"([a-z_]+)=(\d+)",msg)}
    assert nums["value"] == 42 and nums["live"] == 1
    assert not watched or nums["subscribed_tag"] == 24
    data = {k:nums[k] for k in ("debug","same_debug","writable","old_writable","retired_marker")}
    if bounded: data["compiled_runpath"], = re.findall(r"bounded path \[(.*?)\]",msg)
    if watched: data["subscribed_tag"] = nums["subscribed_tag"]
    return data | {"stdout":"42","lookup_1_0":42,"lookup_2_0":"absent"}


def withdraw_extent(src, work, selected, env):
    # Keep the same machine code, DYNAMIC records, addresses and object names.
    original = src.read_bytes()
    raw = bytearray(original)
    sections = h["directory"](original)[3]
    changed = []
    for _,sec in sections:
        if sec[1] not in (2,11): continue
        names = sections[sec[6]][1]
        for at in range(sec[4],sec[4]+sec[5],sec[9]):
            offset, = struct.unpack_from("<I",raw,at)
            name = names[4]+offset
            if raw[name:raw.index(b"\0",name)] != b"subscribed_tag": continue
            size, = struct.unpack_from("<Q",raw,at+16)
            assert size == 8
            raw[at+16] = 0
            changed.append(at+16)
    assert len(changed) == 2 and sum(a!=b for a,b in zip(raw,original)) == 2
    zero = work/"zero-extent"
    shutil.copy2(src,zero)
    zero.write_bytes(raw)
    head,terminal,out = (work/name for name in ["head","terminal","ordinary"])
    for path in (head,terminal,out): shutil.copy2(zero,path)
    phases = run(h["SDK"]/"lean","--run",HERE/"Phases.lean",zero,h["REQUEST"],"29",
                 head,terminal,env=env).stdout.decode().splitlines()
    run(selected,"--set-rpath",h["REQUEST"],"--output",out,zero)
    assert phases[:2] == ["ok","ok"] and sha(out) == sha(head) != sha(terminal)
    readings = {}
    for label,file in [("original",zero),("ordinary",out),("terminal",terminal)]:
        proc = run(file,check=False)
        word, = re.findall(rb"subscribed_tag=(\d+)",proc.stderr)
        assert (proc.returncode,int(word),proc.stdout) == ((71,29,b"") if label=="ordinary" else (0,24,b"42"))
        readings[label] = {"sha256":sha(file),"exit":proc.returncode,"original_word":int(word),"stdout":proc.stdout.decode()}
    return {"changed_file_bytes":changed,"head_terminal_keep":phases,"executions":readings}


def official(work, selected, replacement):
    script = run("git","show",h["SHA"]+":tests/verdef-relocate.sh",cwd=ROOT).stdout
    result = {}
    for label,editor in [("selected",selected),("replacement",replacement)]:
        cwd = work / ("official-"+label)
        cwd.mkdir()
        probe = cwd / "verdef-relocate.sh"
        probe.write_bytes(script)
        probe.chmod(0o755)
        p = run(probe,cwd=cwd,env=h["FIXED"] | {"PATCHELF":str(editor)},check=False)
        products = {f.name:sha(f) for f in sorted((cwd/"scratch/verdef-relocate").glob("vexe-*"))}
        expected = {"vexe-default","vexe-lld"} if label=="selected" else {"vexe-default"}
        assert products.keys() == expected and p.returncode == 1
        result[label] = {"exit":p.returncode,"stdout":p.stdout.decode(),"stderr":p.stderr.decode(),
                         "script":sha(probe),"products":products}
    return result


def check(work,native):
    work.mkdir()
    sources = make_files(work)
    sel = ROOT / "editor/.lake/build/bin/patchelf"
    assert sha(sel) == prior["selected"] and sha(sources["lld"]) == prior["cases"]["vexe-lld"]["sha256"]
    sdk = h["SDK"]
    env = os.environ | {"LEAN_PATH":str(native.parents[1] / "lib/lean"),"PATH":str(sdk)+":"+os.environ["PATH"]}
    cases = {}
    options = {"set":[], "keep":["--no-clobber-old-sections"], "force":["--force-rpath"],
               "print":["--print-rpath","--print-needed"], "page":["--page-size","65536"],
               "small-page":["--page-size","4096"]}
    for case,src in sources.items():
        original = view(src)
        watched = case == "gnu-subscriber"
        live = consume(src,original,work,case=="lld",watched)
        files = [work/"selected-head",work/"selected-terminal"]
        for path in files: path.unlink(missing_ok=True)
        phases = run(sdk / "lean","-DwarningAsError=true","--run",HERE / "Phases.lean",
                     src,h["REQUEST"],"29",*files,env=env).stdout.decode().splitlines()
        result = {}
        for action,flags in options.items():
            result[action] = {}
            for label,editor in [("selected",sel),("replacement",native)]:
                out = work / "file"
                shutil.copy2(src,out)
                cmd = run(editor,*flags,"--set-rpath",h["REQUEST"],out,check=False)
                entry = {"exit":cmd.returncode,"stdout":cmd.stdout.decode(),"stderr":cmd.stderr.decode().strip(),
                         "output":sha(out)}
                if cmd.returncode:
                    assert cmd.returncode == 1 and sha(out) == sha(src)
                else:
                    assert run(editor,"--print-rpath",out).stdout == h["REQUEST"].encode()+b"\n"
                    fields = view(out)
                    assert fields["path_tags"] == [15 if action=="force" else 29]
                    entry["file"] = fields
                    entry["original_sections"] = original_sections(src,out)
                    assert action != "keep" or all(entry["original_sections"].values())
                    entry["run"] = consume(out,original,work,case=="lld",watched)
                result[action][label] = entry
        assert result["set"]["selected"]["exit"] == int(case=="lld")
        assert result["set"]["replacement"]["exit"] == int(case!="lld")
        if case=="lld":
            assert result["set"]["replacement"]["output"] == prior["cases"]["callback"]["sha256"]
            assert result["set"]["replacement"]["run"]["compiled_runpath"] == h["REQUEST"]
        if watched:
            assert phases[:2] == ["DYNAMIC prefix changes a retained reader","ok"]
            assert result["set"]["selected"]["run"]["subscribed_tag"] == 24
        phase_outputs = [sha(file) if file.exists() else None for file in files]
        if any(phase_outputs):
            assert next(digest for digest in phase_outputs if digest) == result["set"]["selected"]["output"]
        cases[case] = {"original":original,"original_run":live,"head_terminal_keep":phases,
                       "head_terminal_bytes":phase_outputs,"actions":result}
        if watched:
            cases[case]["zero_declared_extent"] = withdraw_extent(src,work,sel,env)
    return {"selected_source":SELECTED,"official":official(work,sel,native),"request":h["REQUEST"],"options":options,"selected":cost(sel),
            "replacement":cost(native),"upstream_script_commit":h["SHA"],"cc":run("cc","--version").stdout.decode().splitlines()[0],
            "bfd":run("ld.bfd","--version").stdout.decode().splitlines()[0],"lld":run("ld.lld","--version").stdout.decode().strip(),
            "sources":{str(f.relative_to(ROOT)):sha(f) for f in [JOINT/"FirstRunpath.lean",
                JOINT/"concision/reader.patch",HERE/"roles.patch",HERE/"dispatch.patch"]},
            "cases":cases}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native",type=Path)
    parser.add_argument("--path-laws",action="store_true")
    args=parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-callback-replacement-") as tmp:
        work=Path(tmp)
        native=args.native.resolve() if args.native else build(work)
        result=check(work/"fixtures",native)
        if args.path_laws:
            result["path_laws"]=runpy.run_path(str(HERE/"path-laws.py"))["check"](native,work/"proofs")
        print(json.dumps(result,indent=2))
