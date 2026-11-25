"""Measure the original LLD test and its nearest aligned DYNAMIC-prefix controls."""
import json
from itertools import product
import re
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
direct = runpy.run_path(str(HERE.parent/"selected/replay.py"))
fixture = runpy.run_path(str(direct["ROOT"]/"research/denotation/first-runpath/construction/replay.py"))
h = fixture["h"]
run, sha = h["run"], fixture["digest"]
long = h["REQUEST"]
libdir = direct["package"]["support"]["libdir"]


def test(work, executables):
    for source in ("patchelf.cc","patchelf.h","elf.h"):
        (work/source).write_bytes(run("git","show",h["SHA"]+":src/"+source,cwd=direct["ROOT"]).stdout)
    run("c++","-std=c++17","-O1","patchelf.cc","-o","upstream",cwd=work)
    executables = executables | {"upstream":work/"upstream"}
    h["sources"](work)
    run("cc","-shared","-fPIC","-Wall","-Werror",HERE/"old-debug.c","-o",work/"old-debug.so")
    script = work/"verdef-relocate.sh"
    script.write_bytes(run("git", "show", h["SHA"]+":tests/verdef-relocate.sh", cwd=direct["ROOT"]).stdout)
    script.chmod(0o755)
    wrapper = work/"gap-cc"
    wrapper.write_text("""#!/bin/sh
case " $* " in
  *" -fuse-ld=lld "*" scratch/verdef-relocate/vexe.c "*) exec cc "-Wl,-T,$GAP_SCRIPT" "$@" ;;
esac
exec cc "$@"
""")
    wrapper.chmod(0o755)
    layout = work/"gap.ld"
    base = work/"scratch/verdef-relocate/vexe-lld"
    original = sha(work/"vexe-lld")
    assert original == "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    result = {"script":sha(script), "executables":{k:sha(v) for k,v in executables.items()}, "cases":{}}
    expected = json.loads((HERE.parent/"selected/result.json").read_text())
    assert result["executables"]["direct"] == expected["native"]["sha256"]
    assert result["executables"]["release"] == expected["old"]
    for n in (0,8,16,24,32):
        layout.write_text(f"SECTIONS {{ .dynamic (. + {n}) : {{ *(.dynamic) }} }} INSERT AFTER .init_array;\n")
        run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic",
            "-Wl,--version-script=scratch/verdef-relocate/vexe.map","-Wl,-T,"+str(layout),
            "-o","scratch/verdef-relocate/vexe-lld","scratch/verdef-relocate/vexe.c",cwd=work)
        src = work/"current"
        src.write_bytes(base.read_bytes())
        src.chmod(0o755)
        assert n or sha(src) == original
        tags, _, debug, _, _, _ = h["image"](src.read_bytes())
        dynamic, = [p for _,p in h["directory"](src.read_bytes())[2] if p[0] == 2]
        assert dynamic[3]-tags[25]-tags[27] == n
        version = h["versions"](src)
        env = h["FIXED"] | {"LD_PRELOAD":":".join(str(work/(name+".so")) for name in ("live","arrays","old-debug")),
                            "ORIGINAL_DEBUG_SLOT":str(debug), "ORIGINAL_INIT_SLOT":str(tags[25]),
                            "ORIGINAL_FINI_SLOT":str(tags[26]), "LD_LIBRARY_PATH":str(libdir)}
        def live(f):
            process = run(f,env=env)
            assert process.stdout == b"42"
            readings = {k:int(v) for k,v in re.findall(r"([a-z_]+)=(\d+)", process.stderr.decode())}
            assert readings["live"] == 1 and readings["value"] == 42
            assert readings["fixed_init"] == readings["active_init"] and readings["fixed_fini"] == readings["active_fini"]
            return {k:readings[k] for k in ("debug","live","old_live","same_debug","writable","old_writable",
                                             "fixed_init","fixed_fini","value","retired_marker")}
        case = {"source":sha(src), "version":version, "original":live(src), "actions":{}}
        result["cases"][str(n)] = case
        for name, exe in executables.items():
            actions = {}
            case["actions"][name] = actions
            for keep, flags, path in product((False,True), repeat=3):
                if not flags and not path: continue
                opts = (["--set-rpath",long] if path else [])+(["--no-default-lib"] if flags else [])
                if keep: opts.insert(0,"--no-clobber-old-sections")
                key = "+".join(x for x in opts if x.startswith("--"))
                actions[key] = {}
                for queried in (False,True):
                    out = work/"output"
                    out.write_bytes(b"existing destination")
                    r = run(exe, *(["--print-rpath"] if queried else []), *opts, "--output",out,src,check=False)
                    assert r.stdout == (b"\n" if queried else b"")
                    record = {"exit":r.returncode}
                    if r.returncode:
                        assert r.returncode == 1 and out.read_bytes() == b"existing destination"
                        record["error"] = r.stderr.decode().strip()
                    else:
                        out.chmod(0o755)
                        record.update(file=sha(out), version=h["versions"](out), live=live(out))
                        out_tags = h["image"](out.read_bytes())[0]
                        assert run(exe,"--print-rpath",out).stdout == ((long if path else "")+"\n").encode()
                        assert bool(out_tags.get(0x6ffffffb,0) & 2048) == flags
                        record["original_debug_file_word"] = int.from_bytes(h["image"](out.read_bytes())[-1](debug,8),"little")
                        if name == "upstream":
                            assert record["live"]["old_live"] == int(not keep) and not record["live"]["same_debug"]
                            assert record["live"]["retired_marker"] == int(not keep)
                            assert record["original_debug_file_word"] == (0 if keep else 0x5A5A5A5A5A5A5A5A)
                        else:
                            assert record["live"] == case["original"] and record["version"] == version
                        if flags:
                            no_libc = run(out,check=False)
                            assert no_libc.returncode == 127 and b"libc.so.6" in no_libc.stderr
                    if queried: assert record == actions[key]
                    else: actions[key] = record
                if name in ("release","direct"):
                    assert (actions[key]["exit"] == 0) == (name == "direct" and not (keep and path) and n >= 16*(int(flags)+int(path)))
            # Let the original script decide whether the version section actually moved.
            official = run(script,cwd=work,env=h["FIXED"]|{"PATCHELF":str(exe), "CC":str(wrapper),
                           "GAP_SCRIPT":str(layout)},check=False)
            if name in ("release","direct"):
                assert official.returncode == (77 if name == "direct" and n >= 16 else 1), official
            if name == "upstream": assert official.returncode == 0 and "linker 'lld'" in official.stdout.decode()
            actions["script"] = dict(exit=official.returncode,stdout=official.stdout.decode().strip(),stderr=official.stderr.decode().strip())
    return result


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-lld-prefix-bound-") as tmp:
        work = Path(tmp)
        if len(sys.argv)>1:
            native = Path(sys.argv[1]).resolve()
        else:
            editor = direct["extract"](work)
            direct["call"](["patch","-s","-p1","-i",HERE.parent/"selected/direct.patch"],editor)
            direct["call"](["lake","build","patchelf"],editor)
            native = editor/".lake/build/bin/patchelf"
        print(json.dumps(test(work, {"release":direct["package"]["reference"](work), "direct":native}), indent=2))
