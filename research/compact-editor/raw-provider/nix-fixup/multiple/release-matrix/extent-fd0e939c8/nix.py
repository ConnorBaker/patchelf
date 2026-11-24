"""Match the original held-binary Nix package on three editors and record every ELF."""
from pathlib import Path
import gzip
import hashlib
from itertools import groupby
import json
import os
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
root = next(p for p in here.parents if (p/"editor/Editor/Dynamic.lean").exists())
kit = root/"research/compact-editor/shared-path-inventory/no-clobber/reback/store-references"
previous, candidate, upstream, scanner, receipt = (Path(s).resolve() for s in sys.argv[1:])
tools = {"previous":previous, "candidate":candidate, "upstream":upstream}
store = Path("/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1")
key = store.name.split("-", 1)[0]
absent = "11111111111111111111111111111111-absent"
hashfile = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
env = {k:v for k,v in os.environ.items() if not k.startswith("LD_") and k != "PATCHELF_DEBUG"}
env["LC_ALL"] = "C"
data = {"editors": {k:hashfile(v) for k,v in tools.items()}, "scanner":hashfile(scanner),
        "eligible":[store.name,absent], "store_library":hashfile(store/"lib/libz.so.1"), "cases":{}}
assert (*data["editors"].values(), data["scanner"]) == (
    "a85206f2362ec7f4fadce0c9ae30b0768ac98a609a326b88c86bb70fa2005cb0",
    "611caa82436cb774ef2fdab93abddf94b47285130448035c612f29ce9654665d",
    "fa88d69bd65b2632503a622926e51a295cf00ebd07ba58203d6730e6b25600eb",
    "0f2d6bb31c9f5badffee5854ff60ab01dd60c22d222f62a105159c766a8f1ed1")
with TemporaryDirectory(prefix="patchelf-extent-nix-") as temp:
    work = Path(temp)
    def run(*args):
        return subprocess.run(args, cwd=work, env=env, capture_output=True, check=True).stdout

    run("cc",kit/"consumer.c","-o","consume","-ldl")
    (work/"import.c").write_text((kit/"package.c").read_text()+"\nint a_symbol_name;")
    dirs = ["next-"+"n"*80,"last-"+"l"*100]
    oldlib = store/"lib"
    providers = [oldlib, *(work/s for s in dirs)]
    for i, dest in enumerate(providers[1:]):
        dest.mkdir()
        (work/"provider.c").write_text(f'const char *zlibVersion(void){{return "provider-{i}";}}')
        run("cc","-shared","-fPIC","provider.c","-Wl,-soname,libz.so.1","-o",dest/"libz.so.1")

    for shape, suffix in (("private",""),("shared-terminator",":a_symbol_name")):
        original = work/"import-z.so"
        path = str(oldlib) + suffix
        run("cc","-fuse-ld=bfd","-shared","-fPIC","-O2","import.c","-Wl,--build-id=none,--disable-new-dtags,-rpath,"+path,
            "-L"+str(oldlib),"-l:libz.so.1","-o",original)
        data["cases"][shape] = cases = {}
        for label, tool in tools.items():
            file = original
            cases[label] = rows = []
            for stage, dest in enumerate(providers):
                requested = "$ORIGIN/"+dirs[stage-1] if stage else path
                if stage:
                    target = work/(label+str(stage)+".so")
                    assert run(tool,"--set-rpath",requested,"--output",target,file) == b""
                    file = target
                assert run(tool,"--print-rpath",file).decode().splitlines() == [requested]
                version, elected = run(work/"consume",file).decode().splitlines()
                assert Path(elected).samefile(dest/"libz.so.1") and version == ["1.3.1","provider-0","provider-1"][stage]
                assert re.search(rb"\bB a_symbol_name$", run("nm","-D","--defined-only",file),re.M)
                hits = run(scanner,file,store.name,absent).decode().splitlines()
                positions = [m.start() for m in re.finditer(key.encode(), file.read_bytes())]
                expected = stage == 0 or (label == "upstream" and suffix != "")
                assert len(positions) == int(expected) and hits == ([key] if expected else [])
                rows.append({"elf_sha256":hashfile(file),"rpath":requested,"old_hash_offsets":positions,"nar_matches":hits,
                             "export":"a_symbol_name","version":version,"provider":elected.replace(temp,"$PACKAGE"),
                             "provider_sha256":hashfile(Path(elected))})
        assert len({rows[0]["elf_sha256"] for rows in cases.values()}) == 1
        original_bytes = original.read_bytes()
        source_start = original_bytes.index(path.encode()+b"\0")
        comparison = data.setdefault("lean_diff", {})[shape] = {"source_rpath_file_offset":source_start}
        for i in (1,2):
            old = (work/f"previous{i}.so").read_bytes()
            new = (work/f"candidate{i}.so").read_bytes()
            assert len(old) == len(new)
            changes = [n for n,(a,b) in enumerate(zip(old,new)) if a != b]
            spans = []
            for _, group in groupby(enumerate(changes), lambda kv: kv[1]-kv[0]):
                indexes = [index for _,index in group]
                a,b = indexes[0], indexes[-1]+1
                spans.append({"offset":a,"previous_hex":old[a:b].hex(),"candidate_hex":new[a:b].hex()})
            symbol_bytes = b"a_symbol_name"
            expected_spans = [{"offset":source_start+len(path.encode())-len(symbol_bytes),
                               "previous_hex":symbol_bytes.hex(),"candidate_hex":bytes(len(symbol_bytes)).hex()}]
            assert spans == (expected_spans if suffix else [])
            comparison[str(i)] = {"size":len(old),"changes":spans}
receipt.write_bytes(gzip.compress((json.dumps(data,indent=2,sort_keys=True)+"\n").encode(),mtime=0))
