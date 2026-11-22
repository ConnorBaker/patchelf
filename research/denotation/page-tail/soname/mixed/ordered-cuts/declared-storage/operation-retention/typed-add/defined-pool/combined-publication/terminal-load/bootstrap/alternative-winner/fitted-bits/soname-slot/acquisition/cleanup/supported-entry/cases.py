"""Actual ordinary path publication, Linux entry execution and independently decoded roles."""
from concurrent.futures import ThreadPoolExecutor
import hashlib, json, os, runpy, struct, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = HERE.parent
FIT = P.parents[2]
RESEARCH = next(d for d in P.parents if d.name == "research")
RUN = RESEARCH / "denotation/page-tail/soname/mixed/Run.lean"

def create(w):
    runpy.run_path(str(FIT / "inputs.py"))["make"](w)
    runpy.run_path(str(P.parent / "fixture.py"))["generate"](w)
    for owner in [8, 16, 0, 15]:
        src = bytearray((w / f"path-{owner}").read_bytes())
        word, = struct.unpack_from("<I", src, 360)
        struct.pack_into("<I", src, 360, (word & ~(4095 << 10)) | (328 << 10))
        (w / f"watch-{owner}").write_bytes(src)

def run(sdk, lib, w):
    env = os.environ | {"LEAN_PATH": str(lib)}
    sha = lambda b: hashlib.sha256(b).hexdigest()
    def one(args):
        owner, profile, force = args
        src = w / f"watch-{owner}"
        out = w / f"out-{owner}-{profile}-{force}"
        out.write_bytes(b"sentinel")
        command = [sdk/"lean", "--run", HERE/"Command.lean", profile, src, *(["--force-rpath"] if force else []),
                   "--set-rpath", "/original/long", "--output", out, src]
        proc = subprocess.run(command, cwd=w, env=env, capture_output=True, text=True, timeout=60)
        b = out.read_bytes()
        result = dict(status=proc.returncode, stderr=proc.stderr.strip(), sha=sha(b))
        if proc.returncode:
            assert b == b"sentinel"
        else:
            out.chmod(0o755)
            result["exit"] = subprocess.run([out], timeout=5).returncode
            dyn = subprocess.check_output(["readelf", "-d", out], text=True)
            result["names"] = [x.split("(",1)[1].strip() for x in dyn.splitlines() if any(t in x for t in ["(SONAME)", "(RPATH)", "(RUNPATH)"])]
            result["originalSlot"] = b[328:336].hex()
            result["symbol"] = subprocess.check_output([sys.executable,"-B",P.parent.parent/"replay.py","resident",out,"/original/long"],text=True).strip()
        return f"{owner}/{profile}/{'force' if force else 'set'}", result
    cases = [(i,k,f) for i in [8,16] for k in ["plain","bit","byte","empty","wrong"] for f in [False,True]]
    cases.extend((i,k,True) for i in [0,15] for k in ["plain","bit"])
    with ThreadPoolExecutor(4) as ex:
        rows = dict(ex.map(one, cases))
    for force in ["set","force"]:
        for profile in ["bit","byte"]:
            row=rows[f"8/{profile}/{force}"]
            assert row["status"] == 0 and row["exit"] == 0 and row["originalSlot"] == b"sXXXXXX\0".hex()
            assert row["symbol"] == "True" and len(row["names"]) == 2
        assert rows[f"8/plain/{force}"]["exit"] == 1
        for profile in ["empty","wrong"]: assert rows[f"8/{profile}/{force}"]["status"] == 1
        for profile in ["bit","byte","plain","empty","wrong"]:
            assert rows[f"16/{profile}/{force}"]["exit"] == 0
    predict = runpy.run_path(str(HERE / "source.py"))["predict"]
    for owner in [8,16]:
        b = (w/f"watch-{owner}").read_bytes()
        for force in [False,True]:
            for profile in ["plain","bit","byte"]:
                out, bit, index = predict(b,b"/original/long",force,profile != "plain")
                row=rows[f"{owner}/{profile}/{'force' if force else 'set'}"]
                assert sha(out)==row["sha"] and (out[index]>>bit)&1==row["exit"]
    return rows

if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="entry-cleanup-") as t:
        w=Path(t);create(w);print(json.dumps(run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),w),sort_keys=True,indent=2))
