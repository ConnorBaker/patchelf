"""Record real-loader resolution for one DSO with exact, hinted and mixed RUNPATHs."""
import argparse
import concurrent.futures
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def run(command, cwd, env):
    return subprocess.run(list(map(str, command)), cwd=cwd, env=env,
                          capture_output=True, text=True, check=False)


def note_from_file(path):
    data = path.read_bytes()
    assert data[:6] == b"\x7fELF\x02\x01"
    ph = struct.unpack_from("<Q", data, 32)[0]
    width, count = struct.unpack_from("<HH", data, 54)
    notes = []
    for i in range(count):
        typ, _, start, _, _, size, _, align = struct.unpack_from("<II6Q", data, ph + width*i)
        if typ != 4:
            continue
        off, end, align = start, start+size, max(4, align)
        while off+12 <= end:
            n, d, kind = struct.unpack_from("<III", data, off)
            name = data[off+12:off+12+n]
            desc = start + ((off-start+12+n+align-1)//align)*align
            assert desc+d <= end
            if kind == 0x63a86cb6 and name == b"NixOS\0":
                notes.append(data[desc:desc+d])
            off = start + ((desc-start+d+align-1)//align)*align
    return notes


def main():
    parser = argparse.ArgumentParser()
    for name in ("work", "upstream", "lean", "patched-loader", "patched-lib-dir",
                 "stock-loader", "stock-lib-dir", "zlib-dir", "earlier-lib-dir"):
        parser.add_argument("--"+name, required=True, type=Path)
    parser.add_argument("--expected-version", required=True)
    args = parser.parse_args()
    work = Path(tempfile.mkdtemp(prefix="native-cache-", dir=args.work))
    base_env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
    z = args.zlib_dir.absolute()
    earlier = args.earlier_lib_dir.absolute()
    assert z.name == "lib" and all(str(p).startswith("/nix/store/") for p in (z, earlier))
    assert earlier.is_dir() and not (earlier/"libz.so.1").exists()
    override = work/"override"
    override.mkdir()
    mixed = work/"ordinary-empty"
    mixed.mkdir()
    steps = []
    def checked(command):
        p = run(command, work, base_env)
        steps.append(dict(cmd=list(map(str, command)), code=p.returncode,
                          stdout=p.stdout, stderr=p.stderr))
        write_json(work/"build-commands.json", steps)
        p.check_returncode()
    checked(["cc","-fPIC","-shared","-nostdlib","-Wl,-soname,libz.so.1",
             HERE/"override.c","-o",override/"libz.so.1"])
    images = []
    for mode, first, last in (("exact", earlier, str(z)), ("hint", earlier, str(z.parent)+"/${LIB}"),
                              ("mixed", mixed, str(z))):
        folder = work/mode
        folder.mkdir()
        runpath = f"{first}:{last}"
        source, app = folder/"librequest.so", folder/"app"
        checked(["cc","-fPIC","-shared","-nostdlib","-Wl,-z,defs","-Wl,-soname,librequest.so",
                 "-Wl,-rpath,"+runpath,HERE/"request.c","-L"+str(z),"-lz","-o",source])
        checked(["cc", HERE/"application.c", "-L"+str(folder),"-lrequest","-Wl,-rpath,$ORIGIN",
                 "-Wl,-rpath-link,"+str(z),"-o",app])
        before = digest(source)
        assert note_from_file(source) == []
        images.append(dict(mode=mode,writer="no-note",app=str(app),requester=str(source),
                           source=str(source),input_sha256=before,note_hex=None,
                           first=str(first),runpath=runpath))
        for writer, tool in (("upstream",args.upstream),("lean",args.lean)):
            out = folder/writer
            out.mkdir()
            target = out/"librequest.so"
            shutil.copy2(app,out/"app")
            checked([tool,"--build-resolution-cache","--output",target,source])
            assert digest(source) == before
            descriptor, = note_from_file(target)
            atom = "?"+last if mode=="hint" else "="+str(z/"libz.so.1")
            assert descriptor == b"libz.so.1\0"+atom.encode()+b"\0\0"
            images.append(dict(mode=mode,writer=writer,app=str(out/"app"),requester=str(target),
                               source=str(source),input_sha256=before,note_hex=descriptor.hex(),
                               first=str(first),runpath=runpath))
    loaders={"proposed":(args.patched_loader,args.patched_lib_dir),
             "stock":(args.stock_loader,args.stock_lib_dir)}
    def observe(job):
        image,label,overridden=job
        loader, libcdir = loaders[label]
        case = f"{image['mode']}-{image['writer']}-{label}-"+("override" if overridden else "normal")
        trace, debug = work/(case+".strace"), work/(case+".debug")
        libpath = (str(override)+":" if overridden else "")+str(libcdir)
        env = {"LC_ALL":"C", "LD_DEBUG":"libs", "LD_LIBRARY_PATH":libpath}
        cmd = ["strace","-qq","-e","trace=openat,openat2","-o",str(trace),
               "env","-i",*(f"{k}={v}" for k,v in env.items()),str(loader),"--inhibit-cache",image["app"]]
        p = run(cmd,work,base_env)
        debug.write_text(p.stderr)
        outcome = dict(s.split("=",1) for s in p.stdout.splitlines() if "=" in s)
        probes = [s for s in trace.read_text().splitlines() if image["first"] in s and "libz.so.1" in s]
        direct = "trying cached file="+str(z/"libz.so.1") in p.stderr
        provider = (override if overridden else z)/"libz.so.1"
        noted = image["writer"]!="no-note"
        eligible = label=="proposed" and noted and image["mode"]!="mixed" and not overridden
        ok = (p.returncode==0 and outcome.get("value")==("fixture-override-271" if overridden else args.expected_version)
              and Path(outcome.get("provider","/nonexistent")).resolve()==provider.resolve()
              and bool(probes)==(not overridden and not eligible)
              and direct==(eligible and image["mode"]=="exact"))
        result = dict(case=case,command=cmd,environment=env,returncode=p.returncode,stdout=p.stdout,
                      selected=outcome,provider_sha256=digest(provider),probes=probes,exact_debug=direct,
                      trace_sha256=digest(trace),debug_sha256=digest(debug),
                      actual_requester_sha256=digest(Path(image["requester"])),passed=ok)
        write_json(work/(case+".json"),result)
        return result
    jobs=[(i,l,o) for i in images for l in loaders for o in (False,True)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        results=list(pool.map(observe,jobs))
    write_json(work/"report.json",dict(images=images, results=results, inputs={
        "cc":digest(Path(shutil.which("cc"))), "strace":digest(Path(shutil.which("strace"))),
        "upstream":digest(args.upstream),"lean":digest(args.lean),"zlib":digest(z/"libz.so.1"),
        "loaders":{k:dict(path=str(ld),sha256=digest(ld),libc_sha256=digest(lib/"libc.so.6"))
                   for k,(ld,lib) in loaders.items()}}))
    print(work)
    if not all(row["passed"] for row in results):
        raise SystemExit("An observation differed. Inspect report.json and the raw logs.")
    print(f"{len(results)} provider and lookup-path checks passed.")


if __name__=="__main__":
    main()
