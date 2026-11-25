"""Compare enrolled AArch64 function demands at startup and after a specified call."""
import re
import runpy
import struct
import subprocess
from pathlib import Path

eager = runpy.run_path(str(Path(__file__).resolve().parents[3] / "first-insertion-shared/eager.py"))


def phases(work, fixtures, env, files, compare):
    helpers, moved = eager["helpers"], eager["moved"]
    subjects = {"original": fixtures/"zlib-first"}
    dest = work/"relocated/bin"
    data = bytearray(subjects["original"].read_bytes())
    _, _, _, sections = helpers["directory"](data)
    tags = dict(helpers["table"](subjects["original"])[1])
    pool, = [s for _, s in sections if s[1] == 3 and s[3] == tags[5]]
    pos = data.index(b"abort\0", pool[4], pool[4]+pool[5])
    data[pos:pos+5] = b"absnt"
    def save(name, data):
        subjects[name] = dest/name
        subjects[name].write_bytes(data)
        subjects[name].chmod(0o755)
    save("absent", data)
    rels = compare.metadata.read(subjects["original"], "-Dr")
    rows = {name: (int(slot,16), int(info,16) >> 32) for slot,info,name in re.findall(
        r"^(\w+)\s+(\w+) R_AARCH64_JUMP_SLOT\s+\w+ ([^@ ]+)(?:@\S+)? \+", rels, re.M)}
    addresses = [rows[n][0] for n in ["abort","uncompress2","__gmon_start__"]]
    ordinal = rows["abort"][1]
    assert re.search(r"NOTYPE\s+WEAK\s+DEFAULT\s+UND __gmon_start__", compare.metadata.read(subjects["original"],"--dyn-syms"))
    syms, = [s for _,s in sections if s[1] == 11 and s[3] == tags[6]]
    info = syms[4]+24*ordinal+4
    assert data[info] == 0x12
    data[info] = 0x22
    save("weak",data)
    for name in ["original","absent","weak"]:
        subjects[name+"-rela"] = dest/(name+"-rela")
        eager["coalesce"](subjects[name],subjects[name+"-rela"],moved.REQUESTED)
    upstream = subjects["upstream"] = dest/"upstream"
    assert eager["h"]["invoke"](fixtures/"upstream",subjects["absent"],upstream,["--set-rpath",moved.REQUESTED,"--no-default-lib"])
    data = bytearray(upstream.read_bytes())
    dyn, words = helpers["table"](upstream)
    flags, = [dyn[2]+i*16+8 for i,(tag,_) in enumerate(words) if tag == 0x6ffffffb]
    struct.pack_into("<Q",data,flags,struct.unpack_from("<Q",data,flags)[0] | 1)
    save("file-now",data)
    # Keep the exact installed definitions for the enrolled name/version pairs.
    objects = {k:compare.metadata.provider(f) for k,f in files.items() if k != "old"}
    targets = {"abort","absnt","uncompress2"}
    for role, obj in objects.items():
        dynsyms = compare.metadata.read(files[role],"--dyn-syms")
        for name in targets | {"__gmon_start__"}:
            defined = [ln for ln in dynsyms.splitlines() if re.search(r"\s"+name+r"(?:@\S+)?$",ln) and " UND " not in ln]
            assert bool(defined) == ((role,name) in {("lib","uncompress2"),("system","abort")}), (role,name,defined)
        obj["definitions"] = [row for row in obj["definitions"] if row[0] in targets]
    idx = list(objects)
    resident = f'[⟨{idx.index("interpreter")},[{compare.n(objects["interpreter"]["soname"])}]⟩]'
    system = str(files["system"].parent)
    paths = compare.lean_list(f'(({compare.n(str(files[k].parent))},{compare.n(objects[k]["soname"])}),{idx.index(k)})'
                              for k in ["lib","system"])
    explicit = compare.lean_list(map(compare.n,[str(files["lib"].parent),system]))
    script = ["import Direct", "open PackageBinding", *compare.facts(objects), compare.WORLD,
              f"def installation := world {paths} {resident} []",
              "def main (args : List String) : IO Unit := do", "  for file in args do",
              "    let bytes ← IO.FS.readBinFile file",
              f"    for (called,now) in [([],false),([{addresses[1]}],false),([],true)] do",
              f"      let p ← IO.ofExcept (ElfInput.directSlots bytes {addresses} (some called) now)",
              f"      match directBinding installation {explicit} [] p with",
              '      | .ok bs => IO.println ("ok " ++ String.intercalate "," (bs.map fun b => s!"{b.defining}/{b.value}"))',
              '      | .error .missingSymbol => IO.println "missing"',
              '      | .error e => throw (IO.userError (reprStr e))',
              f'    unless (ElfInput.directSlots bytes [{addresses[2]}] (some [{addresses[2]}])).isOk == false do throw (IO.userError "calling weak symbol")',
              f'    unless (ElfInput.directSlots bytes [0] (some [])).isOk == false do throw (IO.userError "missing site")',
              f'    unless (ElfInput.directSlots bytes [{rows["zlibVersion"][0]}] (some []) true).isOk == false do throw (IO.userError "unversioned strong site")']
    (work/"Phase.lean").write_text("\n".join(script)+"\n")
    proc=subprocess.run(["lean","-DwarningAsError=true","--run","Phase.lean",*subjects.values()],cwd=work,env=env,
                        text=True,stdout=subprocess.PIPE,check=True)
    predictions=iter(proc.stdout.splitlines())
    defs = {sym:f"{k}/{val}" for k,o in objects.items() for sym,ver,val in o["definitions"]}
    results = {}
    ldpath = str(files["lib"].parent)+":"+system
    for name,file in subjects.items():
        before, after, now = [next(predictions).strip() for _ in range(3)]
        resolved = "ok "+",".join(([defs["abort"]] if name.startswith("original") else [])+[defs["uncompress2"]])
        if name.startswith("absent") or name in ("upstream","file-now"):
            resolved = "missing"
        if name.endswith("-rela") or name=="file-now":
            expected = [resolved]*3
        else:
            expected = ["ok","ok "+defs["uncompress2"],resolved]
        assert [before,after,now] == expected,(name,[before,after,now],expected)
        for force,pred in [(False,after),(True,now)]:
            run = moved.run(file,env=moved.FIXED | {"LD_LIBRARY_PATH":ldpath} | ({"LD_BIND_NOW":"1"} if force else {}),check=False)
            if pred=="missing":
                assert run.returncode==127 and b"undefined symbol: absnt" in run.stderr,(file,run)
            else:
                assert run.returncode==0 and run.stdout==b"42 1.3.2 relocated package\n",(file,run)
        results[name] = {"sha256":moved.sha(file),"startup":before,"after_call":after,"immediate":now}
    assert next(predictions,None) is None
    return {"addresses":addresses,"providers":{k:moved.sha(files[k]) for k in objects},"subjects":results}
