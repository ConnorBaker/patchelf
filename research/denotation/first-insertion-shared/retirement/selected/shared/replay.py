"""Rebuild the resource interpretation, verify public proofs and compare the same package."""
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DIRECT = HERE.parent
d = runpy.run_path(str(DIRECT/"replay.py"))
sha = d["package"]["sha"]
patch = HERE/"shared.patch"


def proof(work, editor):
    for name, source in [("Inclusion",DIRECT),("JointWords",DIRECT.parents[1]/"meaning"),("Source",HERE)]:
        shutil.copyfile(source/(name+".lean"),work/(name+".lean"))
    (work/"Verified.lean").write_text("import Source\nimport Inclusion\n")
    env = d["ENV"] | {"LEAN_PATH":os.pathsep.join(map(str,[work, editor/".lake/build/lib/lean",
        editor/"proofs/.lake/build/lib/lean",editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    for mod in ("Snapshot","Inclusion","JointWords","Source","Verified"):
        d["call"](["lean","-o",mod+".olean",mod+".lean"],work,env)
    d["call"](["leanchecker","--fresh","Verified"],work,env)
    return env


def distinctions(work, records, env, exe, prior):
    """Re-read allocation and subscribed bytes independently on the same command inputs."""
    p = d["package"]
    cases = {}
    for align in (8,256):
        (work/"layout.ld").write_text(f"SECTIONS {{ .dynamic ALIGN({align}) : {{ *(.dynamic) }} }} INSERT AFTER .fini_array;\n")
        src = work/"client"
        p["run"]("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd","-Wl,--spare-dynamic-tags=0",
                 "-Wl,-T,layout.ld","client.c","-Linstalled/private","-l:"+p["soname"],"-o",src.name,cwd=work)
        stages = {"original":src}
        if align == 256:
            stages.update({f"subscriber-{n}":work/f"subscriber-{n}" for n in (12,16)})
        for name, file in stages.items():
            key = f"align-{align}-spare-0/{name}"
            assert sha(file) == records[key]["input"]
            parts = subprocess.check_output(["lean",HERE/"ReadSpace.lean"],cwd=work,
                        env=env|{"PREFIX_INPUT":str(file)},text=True).split()
            assert len(parts)==3 and parts[2]=="9" and set(parts[:2])<= {"true","false"}
            cases[key] = {"fits":parts[0]=="true","retained":parts[1]=="true","writes":int(parts[2]),
                          "input":sha(file)}
    assert not cases["align-8-spare-0/original"]["fits"]
    assert all(cases["align-256-spare-0/"+role]["fits"] for role in ("original","subscriber-12","subscriber-16"))
    assert [cases["align-256-spare-0/"+r]["retained"] for r in ("original","subscriber-12","subscriber-16")] == [True,True,False]
    # Produce the opposite combination independently. GNU ld raises the declared alignment
    # while keeping the same section address and preceding 240 bytes.
    (work/"layout.ld").write_text("SECTIONS { .dynamic ALIGN(256) : ALIGN(32) { *(.dynamic) } } INSERT AFTER .fini_array;\n")
    p["run"]("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd","-Wl,--spare-dynamic-tags=0",
             "-Wl,-T,layout.ld","client.c","-Linstalled/private","-l:"+p["soname"],"-o",src.name,cwd=work)
    forced = work/"unqualified"
    first = p["process"](src,[work/"installed/private"])
    flags = subprocess.check_output(["lean",HERE/"ReadSpace.lean"],cwd=work,
        env=env|{"PREFIX_INPUT":str(src),"PREFIX_SCHEDULE":str(forced)},text=True).split()
    assert flags == ["false","true","9"]
    forced.chmod(0o755)
    def section(path):
        (entry,) = [s for _,s in p["support"]["directory"](path.read_bytes())[3] if s[1] == 6]
        return {"va":entry[3],"file":entry[4],"alignment":entry[8]}
    old, after = section(src), section(forced)
    assert old["alignment"] == after["alignment"] == 32 and old["va"] % 32 == 0 and after["va"] % 32 == 16
    public = {role:p["invoke"](bin,src,work/"public",p["flags"]) for role,bin in (("selected",prior),("candidate",exe))}
    assert public["selected"] == public["candidate"] and "error" in public["candidate"]
    cases["declared-alignment-32"] = {"original":sha(src),"scheduled":sha(forced),"geometry":p["geometry"](src),
        "before":old,"after":after,"original_process":first,"scheduled_process":p["process"](forced,[work/"installed/private",p["support"]["libdir"]]),
        "public":public,"fits":False,"retained":True,"writes":9}
    return cases


def package(work, editor, exe, prior):
    env = proof(work,editor)
    r = d["evidence"](work,exe,prior,env)
    direct = json.loads((DIRECT/"result.json").read_text())
    for key in ("base","old","package","source_reads","capacity"):
        assert r[key] == direct[key], key
    r["observations"] = distinctions(work,r["source_reads"],env,exe,prior)
    r["patch"] = sha(patch)
    r["direct_native"] = direct["native"]["sha256"]
    r["direct_record"] = sha(DIRECT/"result.json")
    proofs = [work/(name+".lean") for name in ("Inclusion","JointWords","Source")]
    r["whole"] = dict(lines=r["native"]["lines"]["total"]+sum(len(p.read_bytes().splitlines()) for p in proofs),
                      bytes=r["native"]["source_bytes"]["total"]+sum(p.stat().st_size for p in proofs))
    return r


def scripts(work, exe, prior, editor, output):
    old = runpy.run_path(str(DIRECT/"suite.py"))
    full = old["full"]
    full["replay"].__globals__.update(SOURCE=d["SOURCE"],NATIVE=d["package"]["release"])
    packet = full["replay"](work,prior,d["SOURCE"]+"+"+sha(patch),exe)
    with gzip.open(DIRECT/"suite.json.gz") as f:
        direct = json.load(f)
    for role, records in packet["roles"].items():
        assert records["run"]["ordered_verdicts"] == direct["roles"][role]["run"]["ordered_verdicts"], role
    packet.update(patch_sha256=sha(patch),built_dynamic_sha256=sha(editor/"Editor/Dynamic.lean"),
                  suite_driver_sha256=sha(old["driver"]))
    full["store"](output,packet)


if __name__ == "__main__":
    result, suite = map(lambda p: Path(p).resolve(),sys.argv[1:])
    with TemporaryDirectory(prefix="patchelf-resource-") as tmp:
        work = Path(tmp)
        e = d["extract"](work)
        (work/"Snapshot.lean").write_text(d["snapshot"]((e/"Editor/Dynamic.lean").read_text()))
        d["call"](["patch","-s","-p1","-i",patch],e)
        d["call"](["lake","build","patchelf"],e)
        d["call"]([sys.executable,"-B",DIRECT.parents[1]/"meaning/audit.py",e],d["ROOT"])
        exe = e/".lake/build/bin/patchelf"
        prior = d["package"]["reference"](work)
        assert sha(prior) == d["package"]["release"]
        report = package(work,e,exe,prior)
        (work/"suite").mkdir()
        scripts(work/"suite",exe,prior,e,suite)
        result.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
