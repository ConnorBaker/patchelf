"""A dedicated cache and its GNU build ID through erasure and package relocation."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import runpy
import struct
import subprocess

HERE = Path(__file__).resolve().parent
PATH_REPLAY = runpy.run_path(str(HERE/"residual-path.py"))
PACKAGE = PATH_REPLAY["PACKAGE"]
run = PACKAGE["run"]


def sources(directory):
    built = directory/"edited.so"
    raw = built.read_bytes()
    sh, stride, sections = PACKAGE["sections"](raw)
    named = dict(PACKAGE["fixture"]["sections"](raw))[PACKAGE["CACHE"].encode()]
    cache_row = sh+sections.index(named)*stride
    note_offset, size = named[4:6]
    packet = raw[note_offset:note_offset+size]
    assert size == 104
    moved = bytearray(raw)
    moved.extend(bytes(-len(moved)%named[8]))
    struct.pack_into("<Q",moved,cache_row+24,len(moved))
    moved.extend(packet)
    detached = directory/"copied-named.so"
    detached.write_bytes(moved)

    # Make the same live carrier retain a second record after the cache.
    foreign = struct.pack("<III",4,4,17)+b"PKG\0keep"
    begin = note_offset+size
    assert moved[begin:begin+len(foreign)] == bytes(len(foreign))
    ph = [(at,p) for at,p in PACKAGE["rows"](raw) if p[2] == note_offset and p[0] in (1,4)]
    assert sorted(p[0] for _,p in ph) == [1,4]
    for at,p in ph:
        assert p[5] == p[6] == size
        struct.pack_into("<QQ",moved,at+32,size+len(foreign),size+len(foreign))
    moved[begin:begin+len(foreign)] = foreign
    shared = directory/"shared-foreign.so"
    shared.write_bytes(moved)
    return [built,detached,shared],foreign


def foreign_rosters(directory,detached,foreign):
    raw = detached.read_bytes()
    sh, stride, entries = PACKAGE["sections"](raw)
    named = dict(PACKAGE["fixture"]["sections"](raw))
    cache, gnu = named[PACKAGE["CACHE"].encode()],named[PACKAGE["BUILD_ID"].encode()]
    programs = PACKAGE["rows"](raw)
    (gnu_header,_) = next((at,p) for at,p in programs if p[0] == 4 and p[3] == gnu[3])
    zero = bytearray(raw)
    struct.pack_into("<II",zero,sh+entries.index(gnu)*stride,0,0)
    struct.pack_into("<I",zero,gnu_header,0)
    none = directory/"no-foreign.so"
    none.write_bytes(zero)

    many = bytearray(raw)
    (at,load), = [(at,p) for at,p in programs if p[0] == 1 and p[3] == cache[3]]
    start = load[2]+load[5]
    address = load[3]+load[5]
    assert load[5] == load[6] == cache[5] and many[start:start+len(foreign)] == bytes(len(foreign))
    many[start:start+len(foreign)] = foreign
    struct.pack_into("<QQ",many,at+32,load[5]+len(foreign),load[6]+len(foreign))
    spare = next(at for at,p in programs if p[0] == 0x6474e550)
    struct.pack_into("<IIQQQQQQ",many,spare,4,4,start,address,address,len(foreign),len(foreign),4)

    labels, = struct.unpack_from("<H",raw,62)
    off,size = entries[labels][4:6]
    new_labels = raw[off:off+size]+b".note.package-extra\0"
    table = bytearray(raw[sh:sh+len(entries)*stride])
    struct.pack_into("<QQ",table,labels*stride+24,len(many),len(new_labels))
    many.extend(new_labels)
    many.extend(bytes(-len(many)%8))
    struct.pack_into("<Q",many,40,len(many))
    struct.pack_into("<H",many,60,len(entries)+1)
    many.extend(table+struct.pack("<IIQQQQIIQQ",size,7,2,address,start,len(foreign),0,0,4,0))
    two = directory/"two-foreign.so"
    two.write_bytes(many)
    return none,two


def nominal_copy(directory,stock):
    src = stock.read_bytes()
    note = dict(PACKAGE["fixture"]["sections"](src))[PACKAGE["CACHE"].encode()]
    (at,ph), = [(at,p) for at,p in PACKAGE["rows"](src) if p[0] == 4 and p[3] == note[3]]
    assert ph[2] == note[4] and ph[5] == note[5]
    data = bytearray(src)
    data.extend(bytes(-len(data)%max(4,ph[7])))
    struct.pack_into("<Q",data,at+8,len(data))
    data.extend(src[ph[2]:ph[2]+ph[5]])
    copied = directory/"copied-nominal.so"
    copied.write_bytes(data)
    return copied


def exercise(d,pinned,selected,lib,env,check_nix=False):
    receipt = PACKAGE["compare"](d,pinned,pinned,lib)
    sha = PACKAGE["sha"]
    print("linked",receipt["input_sha256"],"pinned",receipt["upstream"]["native_sha256"],
          "selected",sha(selected.read_bytes()),"GNU build ID",receipt["build_id"],flush=True)
    inputs,foreign = sources(d)
    subprocess.run(["lean","--run",HERE/"DedicatedViewsCheck.lean",*inputs],env=env,check=True)
    subprocess.run(["lean","--run",HERE/"DedicatedPathRootsCheck.lean",inputs[0]],env=env,check=True)
    runpy.run_path(str(HERE/"dedicated-labels.py"))["exercise"](d,inputs[0],env)
    runpy.run_path(str(HERE/"dedicated-subscriber.py"))["exercise"](inputs[0],env)
    empty,multiple = foreign_rosters(d,inputs[1],foreign)
    nominal = nominal_copy(d,inputs[0])
    subprocess.run(["lean","--run",HERE/"DedicatedPathSuccessCheck.lean",inputs[0],inputs[1],nominal,empty,multiple],
                   env=env,check=True)
    if check_nix:
        runpy.run_path(str(HERE/"residual-nix.py"))["path_references"](d,[inputs[0],inputs[1],nominal],selected,lib,env)
    build_id = bytes.fromhex(receipt["build_id"])
    provider = receipt["version"].encode()
    ident = PACKAGE["named"](inputs[0],PACKAGE["BUILD_ID"])
    packet = PACKAGE["named"](inputs[0],PACKAGE["CACHE"])
    def live(file):
        return [bytes.fromhex(line.split(b" ",3)[-1].decode())
                for line in run(d/"observe",file).splitlines() if line.startswith(b"segment 4 ")]
    def section_notes(file):
        raw = file.read_bytes()
        return [(name,raw[r[4]:r[4]+r[5]]) for name,r in PACKAGE["fixture"]["sections"](raw) if r[1] == 7]
    for src in inputs+[nominal,empty,multiple]:
        shared = src.stem == "shared-foreign"
        old = src.read_bytes()
        gnu = [] if src == empty else [ident]
        preceding = [foreign] if src == multiple else []
        retained = [(PACKAGE["BUILD_ID"].encode(),value) for value in gnu]
        if src == multiple: retained.append((b".note.package-extra",foreign))
        assert section_notes(src) == [(PACKAGE["CACHE"].encode(),packet)] + retained
        assert live(src) == preceding+[packet+(foreign if shared else b"")]+gnu
        case = d/src.stem
        case.mkdir()
        for helper in ["call","observe"]:
            (case/helper).symlink_to(d/helper)
        erased, out = case/"erased.so",case/"edited.so"
        ticket = case/"certified-path.so"
        subprocess.run(["lean","--run",HERE/"DedicatedPackageCheck.lean",src,erased]+
                       (["shared"] if shared else ["certified",ticket]),env=env,check=True)
        direct_erase = case/"derived.so"
        subprocess.run(["lean","--run",HERE/"DedicatedRealizationCheck.lean",src,direct_erase,
                        "shared" if shared else "dedicated"],env=env,check=True)
        if not shared: assert direct_erase.read_bytes() == erased.read_bytes()
        want = preceding+([foreign] if shared else [])+gnu
        assert live(erased) == want
        assert section_notes(erased) == retained
        assert run(case/"call",erased).split() == [provider,os.fsencode(lib)]
        run(selected,"--set-rpath","$ORIGIN/z","--output",out,erased)
        assert live(out) == want and section_notes(out) == retained
        if not shared: assert ticket.read_bytes() == out.read_bytes()
        PATH_REPLAY["relocate"](case,out,selected,lib,provider,build_id if gnu else None)

        cpp = case/"upstream.so"
        run(pinned,"--set-rpath","$ORIGIN/z","--output",cpp,src)
        assert PACKAGE["named"](cpp,PACKAGE["CACHE"]) is None
        if src == nominal:
            headers = [r for _,r in PACKAGE["rows"](cpp.read_bytes())]
            loads = [(r[3],r[3]+r[6]) for r in headers if r[0] == 1]
            assert [r[5] for r in headers if r[0] == 4 and
                    not any(lo <= r[3] and r[3]+r[6] <= hi for lo,hi in loads)] == [len(packet)]
            run(case/"call",cpp)
        else:
            cpp_notes = {inputs[0]: [ident], multiple: [packet,foreign,ident]}.get(src,live(src))
            assert live(cpp) == cpp_notes
        direct = subprocess.run([selected,"--set-rpath","$ORIGIN/z","--output",case/"direct.so",src],
                                capture_output=True)
        assert src.read_bytes() == old
        print(src.name,sha(old),"certified",not shared,"direct Lean status",direct.returncode,
              "erased",sha(erased.read_bytes()),"relocated",sha(out.read_bytes()),
              "residual widths",list(map(len,want)),"moved zlib",receipt["version"],flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pinned",type=Path)
    parser.add_argument("selected",type=Path)
    parser.add_argument("--zlib",type=Path,default=PACKAGE["fixture"]["NIX"]/"libz.so.1")
    parser.add_argument("--nix",action="store_true",help="register the final bytes with and without an eligible Nix reference")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-dedicated-source-") as temp:
        scratch = Path(temp)
        base = run("lake","--dir",PATH_REPLAY["ROOT"]/"theory","env","printenv","LEAN_PATH").decode().strip()
        proofs = PATH_REPLAY["ROOT"]/"editor/proofs"
        batteries = proofs/".lake/packages/batteries/.lake/build/lib/lean"
        if not (batteries/"Batteries/Data/List/Basic.olean").exists():
            subprocess.run(["lake","--dir",proofs,"build","Batteries.Data.List.Basic"],check=True)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(scratch),str(batteries),base]))
        modules = ["NoteProjection","OccurrenceErase","ResidualPlan","ResidualFile","ResidualPath","DedicatedReads",
                   "LoadRoster","DedicatedDirectory","DedicatedLabels","DedicatedViews","DedicatedCarriers",
                   "DedicatedResources","DedicatedRealization","DedicatedSource","PathPublication","PathTransport","DedicatedPathRoots","PathZero","DedicatedPath","DedicatedPathSuccess"]
        labels = PATH_REPLAY["ROOT"]/"research/compact-editor/bounded-spelling-roots/LabelElection.lean"
        stable = PATH_REPLAY["ROOT"]/"research/denotation/tests/StableRoles.lean"
        fitting = labels.parent/"OriginalFittingSource.lean"
        for file in [labels,stable,fitting]+[HERE/(module+".lean") for module in modules]:
            subprocess.run(["lean","-DwarningAsError=true","--root="+str(file.parent),"-o",scratch/(file.stem+".olean"),
                            file],env=env,check=True)
        exercise(scratch,args.pinned.resolve(),args.selected.resolve(),args.zlib.absolute(),env,args.nix)
        print(runpy.run_path(str(HERE/"measure-construction.py"))["measure"](scratch,env))
