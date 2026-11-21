"""Check the bare FORCE publication projections on an authenticated 027b prefix."""
import argparse
import gzip
import hashlib
import struct
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sdk", type=Path, help="Lean 4.29.1 bin directory")
parser.add_argument("prefix", type=Path, help="output of ../eligibility/prefix.py")
parser.add_argument("bindings", type=Path, help="JSON stdout from that prefix builder")
parser.add_argument("--report", type=Path)
parser.add_argument("--bash", type=Path, default=Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash"))
parser.add_argument("--native", type=Path, help="027b native binary or its zstd archive, for paired flagFile controls")
args = parser.parse_args()
sdk = args.sdk.resolve()
prefix = args.prefix.resolve()
records = json.loads(args.bindings.read_text())
digest = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix="publication-projection-") as tmp:
    work = Path(tmp)
    env = os.environ | {"LEAN_PATH": f"{work}:{prefix}", "PATH": f"{sdk}:{os.environ['PATH']}"}
    roots = ("PublicationProjection", "OrdinaryPublication", "FittedFile")

    for name in roots:
        file = work / (name + ".lean")
        shutil.copyfile(here / file.name, file)
        subprocess.run([sdk/"lean", "-DwarningAsError=true", "-o", file.with_suffix(".olean"), file],
                       cwd=work, env=env, check=True)
        subprocess.run([sdk/"leanchecker", name], cwd=work, env=env, check=True)
    audit = work / "Audit.lean"
    shutil.copyfile(here / "Audit.lean", audit)
    audited = subprocess.check_output([sdk/"lean", "-DwarningAsError=true", audit],cwd=work,env=env,text=True)
    assert all("owned " + n in audited for n in roots) and "std3" in audited
    seen = {}
    def inspect(name):
        if name in seen:
            return
        base = work if name in roots else prefix
        file = base / Path(*name.split(".")).with_suffix(".lean")
        deps = subprocess.check_output([sdk/"lean","--deps",file],cwd=work,env=env,text=True).splitlines()
        local = {}
        for entry in map(Path,deps):
            for parent in (work,prefix):
                if entry.is_relative_to(parent):
                    dep = ".".join(entry.relative_to(parent).with_suffix("").parts)
                    local[dep] = digest(entry)
        facets = {s: digest(file.with_suffix(s)) for s in
                  (".olean", ".olean.private", ".olean.server", ".ir") if file.with_suffix(s).exists()}
        if base == prefix:
            old = records[name]
            assert digest(file) == old["source"] and old["direct"] == local, name
            assert all(facets[s] == v for s,v in old["facets"].items()), name
        seen[name] = {"source": digest(file), "facets": facets, "direct": local,
                      "physical": len(file.read_bytes().splitlines())}
        for dep in local: inspect(dep)
    inspect("FittedFile")
    summary = {"modules": len(seen), "physical": sum(r["physical"] for r in seen.values()),
               "edges": sum(len(r["direct"]) for r in seen.values()),
               "axioms": audited.splitlines(), "parents": roots}
    probe = work / "TrailerProbe.lean"
    shutil.copyfile(here / probe.name,probe)
    originals = args.bash.read_bytes()
    assert hashlib.sha256(originals).hexdigest() == "7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
    native = args.native
    if native and native.suffix == ".zst":
        with (work/"patchelf").open("wb") as binary:
            subprocess.run(["zstd","-dc",native],stdout=binary,check=True)
        native = work/"patchelf"
        native.chmod(0o700)
    if native:
        native = native.resolve()
        assert digest(native) == "24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768"
    controls = []
    text = b"$ORIGIN/../lib"
    for marker in (0,81):
        data = bytearray(originals)
        assert data[996112] == 0
        data[996112] = marker
        src = work/"src"; src.write_bytes(data)
        assert struct.unpack_from("<Q",data,1043128) == (29,)
        struct.pack_into("<Q",data,1043128,15)
        data[98436:98497] = text + bytes(1) + bytes([88])*(60-len(text))
        out = work/"candidate"; out.write_bytes(data)
        expected = "dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc" if marker == 0 else "71cb0fac9f8614cfe400a07529c40ec3f800bb7565d682e1cd6c8fc45adef8ef"
        assert digest(out) == expected
        observed = subprocess.check_output([sdk/"lean","--run",probe,src,out],cwd=work,env=env,text=True).splitlines()
        assert observed == [f"true 3 {int(bool(marker))} true true true 3","996112 1037904","1059950 1059952","1176494 1176496"], observed
        if native:
            emitted = work/"normal"; emitted.write_bytes(b"sentinel")
            subprocess.run([native,"--force-rpath","--set-rpath",text.decode(),"--output",emitted,src],env=env,check=True)
            assert digest(emitted) == expected
        controls.append({"original":digest(src),"candidate":expected,"restoration":observed,"normal":bool(native)})
    summary["controls"] = controls
    if args.report:
        args.report.write_bytes(gzip.compress(json.dumps({"summary":summary,"bindings":seen},
                                                         sort_keys=True).encode(),mtime=0))
    print(json.dumps(summary, indent=2))
