"""Exercise a supplied normal editor on a relocated package and independently elected header bytes."""
import argparse
import gzip
import json
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parents[1] / "split-payload/packages"
H = runpy.run_path(str(PREVIOUS / "replay.py"))
run, sha, path_for = (H[k] for k in ("run", "sha", "search_path"))
TAG = json.loads(gzip.decompress((PREVIOUS / "result.json.gz").read_bytes()))


def trial(tool, src, dest, path, force):
    args = ["--force-rpath"] if force else []
    first = run(tool, *args, "--set-rpath", path, "--output", dest, src)
    assert first.returncode in (0, 1)
    return H["edit"](tool, src, dest, path, force, first.returncode == 0)


def zlib(work, original, tool, audit):
    src = original / "zlib-first"
    assert sha(src) == TAG["package"]["source"]
    records = {}
    for length in (205,2099,2788,2789,8192):
        for force in (False,True):
            name = f"{'rpath' if force else 'runpath'}-{length}"
            path = path_for(length)
            pkg = work/"prefix"
            shutil.copytree(original/"installed",pkg)
            (pkg/"bin").mkdir()
            dest = pkg/"bin/application"
            row = records[name] = trial(tool,src,dest,path,force)
            if "file" in row:
                public = run("readelf","-dW",dest,check=True).stdout
                assert (b"(RPATH)" in public)==force and (b"(RUNPATH)" in public)!=force
                def observe(want, both=False): return H["process"](dest,pkg,audit,want,both)
                new, old = ("lib","1.3.2"), ("old","1.3")
                row["installed"] = observe(new)
                pkg.rename(work/"moved")
                pkg = work/"moved"
                dest = pkg/"bin/application"
                row["moved"] = observe(new)
                row["both"] = observe(new if force else old,True)
                private = pkg/"lib/libPz.so"
                private.rename(pkg/"withdrawn")
                row["withdrawn"] = observe(None)
                row["competitor_only"] = observe(old,True)
                (pkg/"withdrawn").rename(private)
                row["restored"] = observe(new)
                row["same_preview_file"] = row["file"] == TAG["package"]["rows"]["preview-"+name].get("file")
            shutil.rmtree(pkg)
    return records


def headers(work, fixture, tool, audit):
    w = work/"watch"
    src = w/"scratch/verdef-relocate/vexe-lld"
    src.parent.mkdir(parents=True)
    out = w/"out"
    shutil.copy2(H["HEADER"]/"main.c",w/"vexe.c")
    shutil.copy2(fixture/"vexe.map",w/"vexe.map")
    env = H["ENV"] | {"LD_PRELOAD":str(audit)}
    records = {}
    filesz = json.loads((H["HEADER"]/"receipt.json").read_text())["cases"]["filesz"]
    fixed = {"va":int(filesz["va"],16), "source":filesz["source"], "original_byte":filesz["process_before"][1],
             "original_offset":filesz["offset_before"]}
    for label, prior in (TAG["headers"] | {"old_load_filesz":fixed}).items():
        va = prior["va"]
        (w/"watch.S").write_text(f'.global watched\n.hidden watched\n.type watched,%object\n.set watched,{va:#x}\n'
                                '.size watched,1\n.section .note.GNU-stack,"",%progbits\n')
        run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map",
            "-o","scratch/verdef-relocate/vexe-lld","vexe.c","watch.S",cwd=w,check=True)
        assert sha(src)==prior["source"]
        off,value=H["fixed_byte"](src,va)
        assert value==prior["original_byte"] and off==prior["original_offset"]
        assert run(src,str(value),env=env,check=True).stdout==f"42 {value}\n".encode()
        for n in (205,8192):
            for force in (False,True):
                row = records[f"{label}-{'rpath' if force else 'runpath'}-{n}"] = trial(tool,src,out,path_for(n),force)
                if "file" in row:
                    new_off, actual = H["fixed_byte"](out,va)
                    p = run(out,str(value),env=env)
                    assert (p.returncode,p.stdout,p.stderr)==(int(actual!=value),f"42 {actual}\n".encode(),b"")
                    row.update(source=sha(src),va=va,offset=new_off,original=value,observed=actual,process_exit=p.returncode)
    return records


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("native",type=Path)
    p.add_argument("upstream",type=Path,help="pinned C++ fixture builder")
    p.add_argument("--fixture",type=Path)
    args=p.parse_args()
    with TemporaryDirectory(prefix="patchelf-release-package-") as temp:
        w=Path(temp)
        exe=args.native.resolve()
        fixtures=args.fixture.resolve() if args.fixture else H["pages"].fixtures(w/"fixture",args.upstream.resolve())
        audit=H["audit_library"](w)
        print(json.dumps(dict(native=sha(exe),fixture_upstream=sha(args.upstream),registered_headers=headers(w,fixtures,exe,audit),
                              package=zlib(w,fixtures,exe,audit)),sort_keys=True,indent=2))
