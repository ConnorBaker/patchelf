"""Check an ordinary GNU strip pipeline and the two Nix store-reference inputs."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import zlib

here = Path(__file__).resolve().parent
root = next(p for p in here.parents if (p/"editor/Editor/Dynamic.lean").exists())
kit = root/"research/compact-editor/shared-path-inventory/no-clobber/reback/store-references"
previous, candidate, upstream, scanner, receipt = (Path(s).resolve() for s in sys.argv[1:])
tools = {"previous": previous, "candidate": candidate, "upstream": upstream}
store = Path("/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1")
lib = store/"lib/libz.so.1"
key = store.name.split("-",1)[0]
absent = "11111111111111111111111111111111-absent"
sha = lambda b: hashlib.sha256(b).hexdigest()
digest = lambda f: sha(f.read_bytes())
env = {k:v for k,v in os.environ.items() if not k.startswith("LD_") and k != "PATCHELF_DEBUG"}
env["LC_ALL"] = "C"
data = {"editors":{k:digest(v) for k,v in tools.items()}, "scanner":digest(scanner),
        "store":str(store), "source_zlib":digest(lib), "eligible":[store.name,absent], "requesters":{}}
assert list(data["editors"].values()) == [
    "611caa82436cb774ef2fdab93abddf94b47285130448035c612f29ce9654665d",
    "2b4cf74384d035b066496ce7152c73070d53161aba7ce47286083f69e80722ca",
    "63a23f04e2b4f38f942dc16ef3b840ab9d4a06b82bd1d3fe13c3cb624e942c71"]
assert data["scanner"] == "0f2d6bb31c9f5badffee5854ff60ab01dd60c22d222f62a105159c766a8f1ed1"


def layout(file):
    raw = file.read_bytes()
    h = struct.unpack_from("<HHIQQQIHHHHHH", raw, 16)
    ps = [struct.unpack_from("<II6Q",raw,h[4]+i*h[8]) for i in range(h[9])]
    ss = [struct.unpack_from("<II4QII2Q",raw,h[5]+i*h[10]) for i in range(h[11])]
    names = ss[h[12]][4]
    st = next(s for s in ss if raw[names+s[0]:].split(b"\0",1)[0] == b".dynstr")
    return {"bytes":len(raw), "sha256":sha(raw), "phoff":h[4], "dynstr_file":st[4], "dynstr_va":st[3],
            "pool_sha256":sha(raw[st[4]:st[4]+st[5]]), "load":[r[2:6] for r in ps if r[0] == 1][-1]}


with TemporaryDirectory(prefix="patchelf-nix-strip-") as tmp:
    work = Path(tmp)
    def call(*args, check=True, cwd=work):
        return subprocess.run(args, check=check, capture_output=True, cwd=cwd, env=env)

    def zip_use(file):
        result = call(sys.executable, "-S", here/"zlib_client.py", file, check=False)
        observed = {"status":result.returncode, "stderr":result.stderr.decode().replace(tmp,"$WORK")}
        if result.returncode == 0:
            version, compressed = result.stdout.split(b"\n",1)
            assert version == b"1.3.1" and zlib.decompress(compressed) == bytes(range(256))*257
            observed.update(version=version.decode(),compressed_bytes=len(compressed),compressed_sha256=sha(compressed))
        return observed

    source = work/"zlib-original"
    shutil.copyfile(lib,source)
    data["strip"] = {"binutils":call("strip","--version").stdout.decode().splitlines()[0],
                     "source":layout(source), "source_use":zip_use(source), "payload_bytes":256*257}
    paths = ["$ORIGIN/lib"]
    while len(":".join(paths)) < 8192:
        paths.append(f"$ORIGIN/../plugins/plugin-{len(paths)-1:04d}/lib")
    search = ":".join(paths)
    data["strip"].update(path_bytes=len(search),path_sha256=sha(search.encode()))
    (work/"relocated").mkdir()
    for label, tool in tools.items():
        edited, stripped = work/(label+".so"), work/"relocated"/(label+".so")
        assert call(tool,"--set-rpath",search,"--output",edited,source).stdout == b""
        result = call("strip","-o",stripped,edited)
        pair = {}
        for phase,file in (("edited",edited),("stripped",stripped)):
            printed = call(tool,"--print-rpath",file)
            assert printed.stdout == search.encode()+b"\n"
            pair[phase] = layout(file) | {"consumer":zip_use(file)}
            if phase == "edited" or label != "previous":
                assert pair[phase]["consumer"] == data["strip"]["source_use"]
        pair.update(strip_status=result.returncode,strip_stderr=result.stderr.decode().replace(tmp,"$WORK"))
        data["strip"][label] = pair

    run = lambda *args: call(*args).stdout
    run("cc",kit/"consumer.c","-o",work/"consume","-ldl")
    (work/"import.c").write_text((kit/"package.c").read_text()+"\nint a_symbol_name;")
    dirs = ["next-"+"n"*80,"last-"+"l"*100]
    for i, dirname in enumerate(dirs):
        dest = work/"relocated"/dirname
        dest.mkdir()
        (work/"provider.c").write_text(f'const char *zlibVersion(void){{return "provider-{i}";}}')
        run("cc","-shared","-fPIC","provider.c","-Wl,-soname,libz.so.1","-o",dest/"libz.so.1")

    for shape, suffix in (("private",""),("shared-terminator",":a_symbol_name")):
        original = work/"import-z.so"
        old = str(lib.parent)+suffix
        run("cc","-fuse-ld=bfd","-shared","-fPIC","-O2","import.c",
            "-Wl,--build-id=none,--disable-new-dtags,-rpath,"+old,"-L"+str(lib.parent),"-l:libz.so.1","-o",original)
        cases = data["requesters"][shape] = {}
        for label, tool in tools.items():
            file = original
            rows = cases[label] = []
            for stage in range(3):
                path = "$ORIGIN/"+dirs[stage-1] if stage else old
                if stage:
                    out = work/(label+str(stage)+".so")
                    run(tool,"--set-rpath",path,"--output",out,file)
                    file = work/"relocated"/out.name
                    shutil.move(out,file)
                assert run(tool,"--print-rpath",file) == path.encode()+b"\n"
                returned, provider = run(work/"consume",file).decode().splitlines()
                chosen = work/"relocated"/dirs[stage-1]/"libz.so.1" if stage else lib
                assert returned == ["1.3.1","provider-0","provider-1"][stage] and Path(provider).samefile(chosen)
                assert b" B a_symbol_name\n" in run("nm","-D","--defined-only",file)
                hits = run(scanner,file,store.name,absent).decode().splitlines()
                count = file.read_bytes().count(key.encode())
                expected = stage == 0 or (label == "upstream" and bool(suffix))
                assert count == int(expected) and hits == ([key] if expected else [])
                rows.append({"elf_sha256":digest(file),"path":path,"raw_hash_count":count,"nar_matches":hits,
                             "provider":provider.replace(tmp,"$WORK"),"provider_sha256":digest(chosen),"call":returned})
    assert digest(source) == data["source_zlib"]
receipt.write_bytes(gzip.compress((json.dumps(data,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
