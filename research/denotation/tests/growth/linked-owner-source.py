"""Run the shared GNU vn_file with a separately elected sh_link string table."""
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
replay = runpy.run_path(str(HERE / "pool-section-binding.py"))
common, rows, rename = (replay[k] for k in ("common", "rows", "rename"))


def foreign(source, original, future, name):
    raw = source.read_bytes()
    fields, *_, pool = common["roots"](raw)
    index, = [n for tag,n,_ in fields if tag == 1]
    copy = bytearray(pool)
    copy[index:index+len(original)+1] = original + b"\0"
    seed = source.parent / "seed"
    seed.write_bytes(copy + future + b"\0")
    out = source.parent / name
    common["run"]("objcopy", "--add-section", f".foreign={seed}", source, out)
    raw = bytearray(out.read_bytes())
    _, ss = rows(raw)
    labels = ss[struct.unpack_from("<H",raw,62)[0]][1][4]
    (i, linked), = [(i,at) for i,(at,s) in enumerate(ss)
                    if common["READERS"]["spelling"](raw,labels+s[0]) == b".foreign"]
    version, = [at for at,s in ss if s[1] == 0x6ffffffe]
    struct.pack_into("<I",raw,linked+4,3)
    struct.pack_into("<I",raw,version+40,i)
    out.write_bytes(raw)
    return out,version


def owners(file):
    raw = file.read_bytes()
    fields, *_, pos, pool = common["roots"](raw)
    ps, ss = rows(raw)
    version, = [n for tag,n,_ in fields if tag == 0x6ffffffe]
    load, = [p for _,p in ps if p[0]==1 and p[3]<=version and version+16<=p[3]+p[5]]
    section, = [s for _,s in ss if s[1]==0x6ffffffe]
    assert load[2]+version-load[3] == section[4] and section[7] == 1
    word = section[4]+4
    index, = struct.unpack_from("<I",raw,word)
    linked = ss[section[6]][1]
    assert linked[1] == 3
    spelling = common["READERS"]["spelling"]
    return word,index,pos,linked[4],spelling(pool,index),spelling(raw[linked[4]:linked[4]+linked[5]],index)


def proof(project, work, inputs):
    # Reuse compiled dependencies. The private LinkedOwners.olean shadows only this module.
    theory = project / "theory"
    copies = work / "ElfTheory"
    copies.mkdir()
    for o in (theory/".lake/build/lib/lean/ElfTheory").glob("*.olean"):
        if o.stem != "LinkedOwners":
            (copies/o.name).symlink_to(o)
    src = copies / "LinkedOwners.lean"
    src.write_bytes((theory/"ElfTheory/LinkedOwners.lean").read_bytes())
    subprocess.run(["patch",src,HERE/"linked-owner-source.patch"],check=True)
    leanpath = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=theory,text=True).strip()
    env = os.environ | {"LEAN_PATH":f"{work}:{leanpath}"}
    subprocess.run(["lean","-DwarningAsError=true",f"--root={work}","-o",src.with_suffix(".olean"),src],
                   cwd=theory,env=env,check=True)
    result = subprocess.check_output(["lean","-DwarningAsError=true","--run",HERE/"LinkedOwnerSource.lean",*inputs],
                                     cwd=theory,env=env,text=True)
    print(result,end="")
    answers = result.splitlines()
    assert "whole-frame=false" in answers[0] and "projected=[(932, (39, 660))]" in answers[0]
    assert all("whole-frame=true" in x and "65589, (39, 660)" in x for x in answers[1:4])
    assert "whole-frame=false" in answers[4] and "932, (4375, 660)" in answers[4]


def check(tool, work, project, corrected):
    source = common["build"](work)
    inputs = [source]
    cases = [(b"libold.so",b"box",True),(b"libold.so",b"fox",False),(b"red",b"red",True)]
    for i,(old,future,ok) in enumerate(cases):
        src,version = foreign(source,old,future,f"foreign-{i}")
        inputs.append(src)
        assert owners(src) == (660,15,608,65589,b"libold.so",old) and common["live"](src,source,31)
        out = work/f"out-{i}"
        p = subprocess.run([tool,*rename,"--output",out,src],capture_output=True)
        assert p.returncode == (0 if ok else 1) and out.exists() == ok, p.stderr
        if ok:
            assert owners(out) == (660,35,932,65589,b"box",future) and common["live"](out,source,79)
            assert replay["symbol"](out)[:2] == (932,932 if corrected else 608)
        if i == 0:
            for count in [0,2]:
                raw = bytearray(src.read_bytes())
                struct.pack_into("<I",raw,version+44,count)
                bad = work/f"count-{count}"
                bad.write_bytes(raw)
                assert common["live"](bad,source,31)
                blocked = work/f"refused-{count}"
                p = subprocess.run([tool,*rename,"--output",blocked,bad],capture_output=True)
                assert p.returncode == 1 and not blocked.exists()
    first = common["published"](tool,source,["--set-rpath",replay["replay"]["path"]],"first")
    second = common["published"](tool,first,rename,"second")
    assert owners(second)[:2] == (660,4371) and common["live"](second,source,79)
    if project:
        proof(project,work,inputs+[first])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tool",type=Path)
    parser.add_argument("--corrected-symbol",action="store_true")
    parser.add_argument("--project",type=Path,help="built project for the source proof; requires pinned Lean in PATH")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-verneed-links-") as d:
        check(args.tool.resolve(),Path(d),args.project.resolve() if args.project else None,args.corrected_symbol)
