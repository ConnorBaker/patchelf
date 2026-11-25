"""Compare public operations on an originally 32-aligned zero-spare GNU package."""
import argparse
import gzip
import json
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
k = runpy.run_path(str(HERE/"replay.py"))
p = k["d"]["package"]
record = json.load(gzip.open(p["HERE"]/"joint-result.json.gz"))


def binaries(work):
    _, native = p["build"](work,audit=False)
    single = work/"single"
    shutil.copy2(native,single)
    editor = work/"editor"
    for patch in ("joint-prefix.patch","needed-phase.patch"):
        assert p["sha"](p["HERE"]/patch) == record["source"][patch]
        p["run"]("patch","-s","-p1","-i",p["HERE"]/patch,cwd=editor)
    p["run"]("lake","build","patchelf",cwd=editor,env=k["d"]["ENV"])
    return single,native


def compare(work, single, joint):
    assert p["sha"](single) == record["baseline"]
    assert p["sha"](joint) == record["native"]["sha256"]
    selected = p["reference"](work)
    dest = work/"package"
    dest.mkdir()
    private = dest/"private"
    private.mkdir()
    provider = private/p["soname"]
    nix_zlib = p["support"]["installed"].PROVIDERS["lib"]
    p["run"](selected,"--set-soname",p["soname"],"--output",provider,nix_zlib)
    shutil.copyfile(p["HERE"]/"client.c",work/"client.c")
    (work/"layout.ld").write_text("SECTIONS { .dynamic ALIGN(256) : ALIGN(32) { *(.dynamic) } } INSERT AFTER .fini_array;\n")
    src = work/"client"
    p["run"]("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd","-Wl,--spare-dynamic-tags=0",
             "-Wl,-T,layout.ld","client.c","-Lpackage/private","-l:"+p["soname"],"-o",src.name,cwd=work)
    earlier = json.loads((HERE/"result.json").read_text())["observations"]["declared-alignment-32"]
    assert p["sha"](src) == earlier["original"]
    def read(file):
        (entry,) = [s for _,s in p["support"]["directory"](file.read_bytes())[3] if s[1]==6]
        program, rows = p["support"]["table"](file)
        return dict(section=[entry[4],entry[3],entry[5],entry[8]],program=[program[2],program[3],program[5]],
                    first_tags=rows[:2],path=p["run"](selected,"--print-rpath",file).stdout.decode().strip(),
                    flags=[val for tag,val in rows if tag==0x6ffffffb])
    paths,flag = p["path"],p["flags"]
    cases = {"set":[paths],"flag":[flag],"both":[paths+flag],"reverse":[flag+paths],
             "set_then_flag":[paths,flag],"flag_then_set":[flag,paths],
             "printed":[["--print-rpath","--print-needed"]+flag+paths],
             "keep":[["--no-clobber-old-sections"]+paths+flag]}
    results = {}
    for role, exe in (("selected",selected),("single",single),("joint",joint)):
        operations = {}
        for name, steps in cases.items():
            source = src
            runs = []
            for i, argv in enumerate(steps):
                target = dest/f"out-{i}"
                outcome = p["invoke"](exe,source,target,argv)
                runs.append(dict(input=p["sha"](source),argv=argv,**outcome))
                if "error" in outcome: break
                live = read(target)
                supplies = [p["support"]["libdir"]] if live["path"] else [private,p["support"]["libdir"]]
                process = p["process"](target,supplies)
                runs[-1].update(readings=live,process=process)
                if live["path"] and live["flags"]:
                    runs[-1]["unsupplied_libc"] = p["process"](target,[])
                    provider.rename(work/"withdrawn")
                    try:
                        runs[-1]["withdrawn"] = p["process"](target,supplies)
                    finally:
                        (work/"withdrawn").rename(provider)
                source=target
            operations[name]=runs
        results[role] = operations
    for role, operations in results.items():
        for name, runs in operations.items():
            assert len(runs) == 1, (role,name,runs)
            answer = runs[0]
            success = role == "joint" and name in ("both","reverse","printed")
            assert ("file" in answer) == success, (role,name,answer)
            if not success:
                assert answer["stdout"] == ("\n" if name == "printed" else "")
                continue
            out = answer["readings"]
            assert out["section"] == [65760,4260064,448,32] and out["program"] == out["section"][:3]
            assert answer["process"] == "debug=1/1 same_slot=1 path=0/1 flags=0/2048 prefix=251/29"
            assert out["path"] == "$ORIGIN/private" and out["flags"] == [2048]
            assert answer["unsupplied_libc"] == {"exit":127,"missing":"libc.so.6"}
            assert answer["withdrawn"] == {"exit":127,"missing":p["soname"]}
    accepted = results["joint"]
    assert len({accepted[name][0]["file"] for name in ("both","reverse","printed")}) == 1
    assert accepted["printed"][0]["stdout"] == "\n"+p["run"](joint,"--print-needed",src).stdout.decode()
    return dict(source=p["sha"](src),source_layout=p["geometry"](src),source_readings=read(src),
                source_process=p["process"](src,[private]),provider=[p["sha"](nix_zlib),p["sha"](provider)],
                natives=dict(selected=p["sha"](selected),single=p["sha"](single),joint=p["sha"](joint)),cases=results)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    parser.add_argument("--natives",nargs=2,type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-joint-alignment-") as tmp:
        work=Path(tmp)
        pair = [f.resolve() for f in args.natives] if args.natives else binaries(work)
        result=compare(work,*pair)
        args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
