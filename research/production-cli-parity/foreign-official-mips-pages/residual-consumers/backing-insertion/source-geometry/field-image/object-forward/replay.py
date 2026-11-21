"""Re-elaborate only the seven object proof/test leaves on the pinned field-image+Worlds prefix."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import os
import struct
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p/".git").exists())
sdk, *inputs = (Path(arg).resolve() for arg in sys.argv[1:])
assert inputs, "supply the verified field-image, reelection, Worlds and actual product libraries"
manifest = json.loads((here/"bindings.json").read_bytes())["modules"]
leaves = ["ObjectReads","ObjectFields","ObjectBytes","ObjectMeaning","ObjectGuard","ObjectSource","ObjectCases"]
def blob(rev, path):
    return subprocess.check_output(["git","-C",repo,"show",rev+":"+path])
def digest(path):
    return sha256(path.read_bytes()).hexdigest()

with TemporaryDirectory(prefix="mips-object-source-") as tmp:
    work = Path(tmp)
    paths = [work, *inputs]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)), PATH=str(sdk/"bin")+":"+os.environ["PATH"])
    def run(*args, **kwargs):
        return subprocess.run(args, check=True, cwd=work, env=env, **kwargs)
    def verify(module):
        row = manifest[module]
        rel = Path(*module.split("."))
        root = next(p for p in paths if (p/rel.with_suffix(".olean")).is_file())
        for ext, expected in row["facets"].items():
            assert digest(root/rel.with_suffix(ext)) == expected, (module, ext)
    for module in sorted(manifest.keys()-set(leaves)):
        verify(module)
    for name in leaves:
        source = here/(name+".lean")
        assert digest(source)==manifest[name]["source"], name
        deps = run("lean","--deps",source, capture_output=True,text=True).stdout.splitlines()
        project = []
        for dep in map(Path,deps):
            if sdk in dep.parents:
                continue
            root = max((p for p in paths if p in dep.parents),key=lambda p: len(p.parts))
            project.append(".".join(dep.relative_to(root).with_suffix("").parts))
        assert sorted(project) == sorted(manifest[name]["imports"]), (name, project)
        run("lean","-DwarningAsError=true","-R",here,"-o",work/(name+".olean"),source)
        verify(name)
    run("leanchecker","ObjectSource")
    run("leanchecker","ObjectCases")
    base = "research/production-cli-parity"
    packed = blob("73ea49ca",base+"/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz")
    data = gzip.decompress(packed)
    assert sha256(data).hexdigest()=="3198294b42d846bf7e7d06896ac9f39b917acfed656c6b0ec25ab65d11fdd29a"
    for layout,marker in [("free",0),("occupied",1)]:
        old = bytearray(data)
        old[2008] = marker
        (work/(layout+".elf")).write_bytes(old)
        for name,offset in [("tag",556),("index",560)]:
            case = bytearray(old)
            symbol = 0x107cc+53*16
            assert struct.unpack_from("<IIBBH",case,symbol+4)==(0x40021c,0,1,0,6)
            struct.pack_into("<II",case,symbol+4,0x400000+offset,1)
            (work/(layout+"-"+name)).write_bytes(case)
    def cases(request, names):
        return run("lean","--run",here/"ObjectCases.lean",request,*names,capture_output=True,text=True).stdout
    result = cases("/nonexistent:$ORIGIN/libs",["free.elf","occupied.elf","free-tag","free-index","occupied-tag","occupied-index"])
    provider = gzip.decompress(blob("471decca",base+"/foreign-official-mips-pages/version-filename-origin/libfoo.gz"))
    (work/"provider.elf").write_bytes(provider)
    generator = here.parent/"source-layout/Fixtures.lean"
    assert generator.read_bytes() == blob("cea25e97d",str(generator.relative_to(repo)))
    run("lean","--run",generator,"provider.elf")
    result += cases("$ORIGIN/libss",["provider.elf.prepared","provider.elf.occupied"])
    assert result==(here/"observations.txt").read_text(), result
    print("Eight original-source cases and both kernel roots passed.")
