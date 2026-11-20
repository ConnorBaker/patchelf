"""Pass a matching Lean executable and import root with PathSymbolNames + ClassDynamicRows."""
import gzip, hashlib, json, os, pathlib, re, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent
lean, imports = (pathlib.Path(a).resolve() for a in sys.argv[1:])
digest = lambda b: hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as name:
    root = pathlib.Path(name)
    target = pathlib.Path("Patchelf/Elf/PathDynamicAdvance")
    for part in [pathlib.Path(), pathlib.Path("Patchelf"), pathlib.Path("Patchelf/Elf")]:
        (root/part).mkdir(exist_ok=True)
        for p in (imports/part).iterdir():
            if str(p.relative_to(imports)) in ["Patchelf","Patchelf/Elf"]: continue
            if p.parent == imports/target.parent and p.name.startswith(target.name+"."): continue
            (root/part/p.name).symlink_to(p)
    env = dict(os.environ, LEAN_PATH=str(root))
    def run(*args):
        return subprocess.check_output(args,cwd=root,env=env,text=True)
    src = (here/"PathDynamicAdvance.lean").read_text()
    assert digest(src.encode()) == "a6cbf93175dd5fba83d67a4461c5c9747daf2344c2c060bd77f8cf07fec2080e"
    (root/target.with_suffix(".lean")).write_text(src)
    run(lean, "-DwarningAsError=true","-DmaxHeartbeats=200000","-o",target.with_suffix(".olean"),target.with_suffix(".lean"))
    body = src[src.index("def advancePathAt "):src.index("  need ((← pathSymbolNames out)")]
    body = body.replace("def advancePathAt ", "def probed ",1).replace(": Except String ByteArray := do",": Except String String := do",1)
    (root/"Probe.lean").write_text("import Patchelf.Elf.PathDynamicAdvance\nnamespace Patchelf.Elf.ClassView\nopen StoredNeeded\n"+body+(here/"probe-tail.txt").read_text())
    (root/"base.so").write_bytes(gzip.decompress((here/"base.so.gz").read_bytes()))
    files=["control.so","counter.so"]
    for choice, file in zip(["ordinary","alias"],files):
        run(sys.executable,here/"fixture.py","base.so",choice,file)
    outs = run(lean,"--run",here/"Outer.lean",*files).splitlines()
    assert outs == ['Except.ok ()','Except.error "no compatible in-backing DYNAMIC advance"']
    results=[]
    for f,outer in zip(files,outs):
        lines=run(lean,"--run","Probe.lean",f).splitlines()
        s=lines[0].replace(r"\n"," ")
        prefix=s.split(" oldNames=")[0].replace(r'\"','"')
        assert "fields=24 words=13 readSpans=26" in prefix
        assert "worldRows=true sectionRows=true" in prefix
        assert ("names=true" in prefix) == (f==files[0])
        assert ('advanced symbol names differ' in prefix) == (f==files[1])
        assert all("no room for advanced DYNAMIC" in l for l in lines[1:])
        names=[]
        for part in (s.split("oldNames=")[1].split("newNames=")):
            names.append(sorted(set(bytes(map(int,n.split(','))).decode() for n in re.findall(r'data := #\[([\d\s,]+)\]',part))))
        results.append(dict(file=f,sha256=digest((root/f).read_bytes()),at_one=prefix,outer=outer,names=names))
    assert results[1]['names'] == [['ion.so.1','stub'],['l-observed-version.so.1','stub']]
    print(json.dumps(results,indent=2))
