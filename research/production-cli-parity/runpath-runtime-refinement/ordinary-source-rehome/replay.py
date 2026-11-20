"""Compare measured native and executable ELF observations on original and single-root controls."""
import argparse, hashlib, json, os, pathlib, shutil, struct, subprocess
P = pathlib.Path
parser = argparse.ArgumentParser(description=__doc__)
for flag in ("worlds", "out", "lake", "mathlib", "imports", "reader", "writer", "remover"):
    parser.add_argument("--" + flag, required=True, type=P)
parser.add_argument("--reader-imports", type=P, help="Separate source-consistent observer/remover build")
a = parser.parse_args()
a.out = a.out.resolve()
a.out.mkdir(exist_ok=False, parents=True)
def run_lean(entry, *args, refusal=False):
    env = {k:os.environ[k] for k in ("HOME","PATH","LANG","LC_ALL","TMPDIR") if k in os.environ}
    env["LEAN_PATH"] = str((a.reader_imports if a.reader_imports is not None and entry!=a.writer else a.imports).resolve())
    r = subprocess.run([a.lake.resolve(),"env","lean","-DwarningAsError=true","--run",entry.resolve(),*args],
                       cwd=a.mathlib, env=env, text=True, capture_output=True)
    if refusal:
        assert r.returncode != 0 and "mapped retained windows" in r.stderr, (r.stderr,r.stdout)
    else:
        assert r.returncode == 0, (r.stderr,r.stdout)
    return r.stdout
def native(file, lib):
    return [[subprocess.run([file],env={"PATH":"/usr/bin:/bin","LANG":"C"} |
                            ({"LD_LIBRARY_PATH":str(lib)} if explicit else {}) |
                            ({"LD_BIND_NOW":"1"} if eager else {}),capture_output=True,timeout=10).returncode
             for eager in (False,True)] for explicit in (False,True)]
def sha(b):
    return hashlib.sha256(b).hexdigest()
cases = {}
for mode in ("now","lazy"):
    world = a.worlds.resolve()/mode
    for root,expected in ((0x818,22),(0x560,11)):
        case = a.out/f"{mode}-{root}"
        lib = case/"lib"
        lib.mkdir(parents=True)
        provider = world/"libboth.so"
        shutil.copyfile(provider, lib/provider.name)
        src,mid,end = (case/x for x in ("original","middle","removed"))
        raw = bytearray((world/(mode+"-swap")).read_bytes())
        dynamic = (0xfdc8,448) if mode=="now" else (0xfe08,432)
        tag, = [i for i in range(dynamic[0],sum(dynamic),16) if struct.unpack_from("<Q",raw,i)[0]==23]
        assert struct.unpack_from("<Q",raw,tag+8)[0]==0x818
        struct.pack_into("<Q",raw,tag+8,root)
        src.write_bytes(raw)
        text = "$ORIGIN/lib"
        if root==0x818:
            for action in ("ready","set"):
                run_lean(a.writer,action,"adjacent",src,text,mid,refusal=True)
                assert not mid.exists()
        ready = run_lean(a.writer,"ready","jmprel",src,text,mid).strip()
        assert f"watch={root},144" in ready and not mid.exists(), ready
        run_lean(a.writer,"set","jmprel",src,text,mid)
        run_lean(a.remover,mid,end)
        files=[src,mid,end]
        rows=[json.loads(r)["reads"] for r in run_lean(a.reader,*files).splitlines()]
        assert len(rows)==3 and all("ok" in v for row in rows for v in row.values())
        assert all(row[k]==rows[0][k] for row in rows for k in rows[0] if k!="paths")
        assert rows[0]["paths"]==rows[2]["paths"] and rows[0]["paths"]["ok"][0]==[]
        assert rows[1]["paths"]["ok"]==[[[29,list(text.encode())]],rows[0]["paths"]["ok"][1]]
        assert all(x.read_bytes()[root:root+144]==raw[root:root+144] for x in files)
        for f in files:
            f.chmod(0o755)
        execution=[native(f,lib) for f in files]
        assert execution==[[[127,127],[expected,expected]],[[expected,expected],[expected,expected]],[[127,127],[expected,expected]]]
        assert src.read_bytes()==raw and provider.read_bytes()==(lib/provider.name).read_bytes()
        cases[case.name]=dict(sourceReady=ready,files=[sha(f.read_bytes()) for f in files],
            provider=sha(provider.read_bytes()),native=execution,watch=sha(raw[root:root+144]),
            observations=[{k:sha(json.dumps(v,sort_keys=True).encode()) for k,v in row.items()} for row in rows])
print(json.dumps(cases,indent=2))
