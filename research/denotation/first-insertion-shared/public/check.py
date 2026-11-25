"""Apply first numeric and first named requests to the same running GNU ELF."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ROLES = ROOT / "research/denotation/first-runpath/joint/roles"
controls = runpy.run_path(str(ROLES / "check.py"))
moved, installed, run = (controls[key] for key in ("moved", "installed", "run"))
PATH = ["--set-rpath", "$ORIGIN/lib"]
DEBUG = ["--add-debug-tag"]
SONAME = "lib-first-insertion-private.so"


def table(file):
    raw = file.read_bytes()
    assert raw[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH",raw,16) == (3,183)
    offset, = struct.unpack_from("<Q",raw,32)
    width, count = struct.unpack_from("<HH",raw,54)
    ph = (struct.unpack_from("<II6Q",raw,offset+i*width) for i in range(count))
    dynamic, = [p for p in ph if p[0] == 2]
    start, size = dynamic[2], dynamic[5]
    rows = list(struct.iter_unpack("<QQ", raw[start:start+size]))
    stop = next(i for i,(tag,_) in enumerate(rows) if tag == 0)
    return start, dynamic[3], len(rows)-stop-1, rows[:stop]


def observe(tool, file, lib):
    start, va, spare, rows = table(file)
    main = run(file, "-", str(dict(rows)[5])).stdout.decode().strip()
    private = run(file, SONAME, str(dict(table(lib)[3])[5]), check=False)
    path = run(tool, "--print-rpath", file).stdout.decode().rstrip("\n")
    assert private.returncode == (0 if path else 2)
    if path:
        assert path == PATH[1] and private.stdout.strip() == b"-1 0 1"
    debug = [i for i,(t,_) in enumerate(rows) if t == 21]
    assert len(debug) <= 1 and main.split()[0] == ("1" if debug else "-1")
    return {"file": moved.sha(file), "dynamic": [start,va], "remaining":spare, "live_main":main,
            "debug_ordinal":debug[0] if debug else None, "debug_operand":va+16*debug[0]+8 if debug else None, "path":path,
            "private_call_exit":private.returncode}


def at_main(file, formats, reads):
    rows = table(file)[3]
    main, = [int(line.split()[0],16) for line in run("nm","-n",file).stdout.decode().splitlines() if line.endswith(" T main")]
    # Compute the PIE load bias separately in each process.
    query = 'printf "observer '+formats+'\\n", '+", ".join(reads)
    result = run("gdb","-nx","-batch","-iex","set debuginfod enabled off","-ex","set disable-randomization off",
                 "-ex","start","-ex",f"set $bias = (long)&main-{main}","-ex",query,
                 "--args",file,"-",str(dict(rows)[5]))
    line, = [line.split() for line in result.stdout.decode().splitlines() if line.startswith("observer ")]
    return [int(v) for v in line[1:]]


def rendezvous(file, fixed_slots):
    _, va, _, rows = table(file)
    i, = [i for i,(tag,_) in enumerate(rows) if tag == 21]
    active = va+16*i+8
    reads = [f"*(long*)($bias+{active})!=0"]
    reads += [f"*(long*)($bias+{v})==*(long*)($bias+{active})" for v in fixed_slots]
    live, *fixed = at_main(file,"%d %d %d",reads)
    assert live == 1
    return [bool(v) for v in fixed]


def edit(tool, original, out, flags):
    out.write_bytes(b"existing destination")
    p = run(tool,*flags,"--output",out,original,check=False)
    assert p.stdout == (b"\n" if "--print-rpath" in flags else b"")
    if p.returncode:
        assert p.returncode == 1 and out.read_bytes() == b"existing destination"
        return {"error":p.stderr.decode().strip()}
    assert not p.stderr
    out.chmod(0o755)


def gnu(work, tools, spare):
    program = runpy.run_path(str(ROOT/"editor/tests/debug_move.py"))["OBSERVER"]
    source = work/"source"
    (work/"main.c").write_text(program)
    run("cc","-fuse-ld=bfd","-fPIE","-pie",f"-Wl,-z,relro,-z,separate-code,--spare-dynamic-tags={spare}",
        "main.c","-ldl","-o","source",cwd=work)
    start, _, remaining, rows = table(source)
    assert remaining == spare-1 and all(t != 29 and t != 15 for t,v in rows)
    index, = [i for i,(t,_) in enumerate(rows) if t == 21]
    body = bytearray(source.read_bytes())
    struct.pack_into("<Q",body,start+16*index,16)
    source.write_bytes(body)
    lib = work/"lib"/SONAME
    baseline = observe(tools["release"],source,lib)
    records = {"original":baseline}
    fixed_slots = None
    old_va = table(source)[1]
    operands = [old_va+16*next(i for i,(t,_) in enumerate(rows) if t == tag)+8 for tag in (5,10)]
    released_named = None
    released_keep_va = None
    for name,tool in tools.items():
        cases = {}
        for key,operations in [
            ("numeric",[DEBUG]), ("named",[PATH]), ("printed-named",[["--print-rpath",*PATH]]),
            ("keep-named",[["--no-clobber-old-sections",*PATH]]),
            ("numeric-then-named",[DEBUG,PATH]), ("named-then-numeric",[PATH,DEBUG]),
            ("combined-numeric-first",[[*DEBUG,*PATH]]), ("combined-named-first",[[*PATH,*DEBUG]])]:
            current = source
            for i,flags in enumerate(operations):
                out = work/f"result-{i}"
                failed = edit(tool,current,out,flags)
                if failed:
                    cases[key]=failed
                    break
                current=out
            else:
                cases[key]=observe(tool,current,lib)
                if spare == 1 and key == "named":
                    if name == "release":
                        released_named = current.read_bytes()
                    if name == "candidate":
                        emitted = current.read_bytes()
                        changed = [i for i,(a,b) in enumerate(zip(released_named,emitted)) if a != b]
                        records["named_byte_delta"] = {"lengths":[len(released_named),len(emitted)],
                            "changed_in_common_extent":len(changed), "first_16_offsets":changed[:16]}
                if spare == 1 and name != "upstream" and key in ("named","keep-named","printed-named"):
                    cases[key]["original_operand_addresses"]=operands
                    cases[key]["original_operand_read"]=at_main(current,"%lu %lu",
                        [f"*(unsigned long*)($bias+{addr})" for addr in operands])
                if key == "keep-named" and name != "upstream":
                    original_end = start + 16*(len(rows)+1+remaining)
                    assert current.read_bytes()[start:original_end] == source.read_bytes()[start:original_end]
                    if name == "release":
                        released_keep_va = cases[key]["dynamic"][1]
                    va = cases[key]["dynamic"][1]
                    cases[key]["selected_table_va"] = released_keep_va
                    cases[key]["selected_and_active_row"] = at_main(current,"%lu %lu %lu %lu",
                        [f"*(unsigned long*)($bias+{v})" for v in (released_keep_va,released_keep_va+8,va,va+8)])
                if spare == 1 and name != "upstream" and len(operations) == 2:
                    if fixed_slots is None:
                        table_va = cases[key]["dynamic"][1]
                        fixed_slots = [table_va + 8, table_va + 24]
                    cases[key]["fixed_slots"] = fixed_slots
                    cases[key]["fixed_live_debug"] = rendezvous(current, fixed_slots)
        assert cases["named"] == cases["printed-named"]
        assert cases["combined-numeric-first"] == cases["combined-named-first"]
        if name != "upstream":
            assert cases["combined-named-first"].get("file") == cases["named-then-numeric"].get("file")
        records[name]=cases
    return records


def check(work, candidate):
    moved.build(work)
    run("cc","-shared","-fPIC","-Wall","-Werror",controls["source"]["PRIOR"]/"readers/arrays.c","-o",work/"arrays.so")
    tools = {"release":ROOT/"editor/.lake/build/bin/patchelf", "upstream":work/"upstream"}
    if candidate:
        tools["candidate"]=candidate
    baseline = json.loads((ROLES/"result.json").read_text())
    assert moved.sha(tools["upstream"]) == baseline["upstream"] and moved.sha(tools["release"]) == baseline["selected"]
    (work/"lib").mkdir()
    (work/"provider.c").write_text("int call(void){return 73;}\n")
    run("cc","-nostdlib","-shared","-fPIC",f"-Wl,-soname,{SONAME}","provider.c","-o",work/"lib"/SONAME,cwd=work)
    result={"natives":{k:moved.sha(v) for k,v in tools.items()}, "gnu":{str(n):gnu(work,tools,n) for n in [1,4]}}
    installed.installed(work,{"lean":moved.LEAN,"upstream":tools["upstream"]},moved.OLD,moved.REQUESTED,moved.live,moved.write)
    result["lld"]={}
    for name,tool in tools.items():
        records={}
        for label,file,path in [("official",work/"vexe",controls["source"]["path"]),("zlib",work/"zlib-first",moved.REQUESTED)]:
            assert moved.sha(file)==(baseline["official"]["runpath"]["source"] if label=="official" else baseline["package"]["candidate-runpath"]["source"])
            for force,tag in [(False,"runpath"),(True,"rpath")]:
                args=["--force-rpath"] if force else []
                out=work/"first"
                failed=edit(tool,file,out,[*args,"--set-rpath",path])
                if failed:
                    rec=failed
                elif label=="official":
                    assert run(out).stdout==b"42" and run(tool,"--print-rpath",out).stdout==path.encode()+b"\n"
                    before_versions, after_versions = moved.versions(file), moved.versions(out)
                    assert before_versions != after_versions
                    rec={"file":moved.sha(out), "versions":after_versions, "stdout":"42"}
                else:
                    obs=controls["package_case"](work,tool,name+"-"+tag,force,False)
                    assert moved.sha(out) == obs["file"]
                    rec={k:obs[k] for k in ("file","both","uncontested","withdrawn_no_alternative","same_live_debug")}
                records[label+"-"+tag]=rec
        result["lld"][name]=records
    # Keep the policies distinguishable while storing just one digest of all command and process records.
    def digest(record):
        return hashlib.sha256(json.dumps(record,sort_keys=True).encode()).hexdigest()
    return {"natives":result["natives"],"sources":{k:v["original"]["file"] for k,v in result["gnu"].items()},
            "gnu_receipts":{k:{name:digest(case[name]) for name in tools} for k,case in result["gnu"].items()},
            "lld_receipts":{name:digest(record) for name,record in result["lld"].items()},
            "changed_earlier_results":{n:[k for k,v in case["release"].items() if v!=case["candidate"][k]]
                 for n,case in result["gnu"].items() if "candidate" in tools},
            "named_byte_delta":result["gnu"]["1"].get("named_byte_delta"),
            "full_table":{name:{key:result["gnu"]["1"][name][key] for key in ("named","keep-named","numeric-then-named","named-then-numeric")}
                          for name in tools if name!="upstream"},
            "spare_keep":{name:result["gnu"]["4"][name]["keep-named"] for name in tools if name!="upstream"},
            "new_outputs":{label:record.get("file",record.get("error")) for label,record in result["lld"].get("candidate",{}).items()}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path, nargs="?")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-first-public-") as tmp:
        print(json.dumps(check(Path(tmp),args.candidate.resolve() if args.candidate else None),indent=2))
