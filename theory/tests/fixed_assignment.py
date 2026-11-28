"""Repeat actual fixed setters on the seven first-insertion outputs and an i386 DSO."""
import argparse
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
PATH = "/foo:/bar:/xxxxxxxxxxxxxxx"
ARCHES = ("amd64","hurd-i386","i386","kfreebsd-amd64","kfreebsd-i386","mips","mipsel")
SENTINEL = b"unpublished output"


def run(tool, *args):
    return subprocess.run([tool,*args],capture_output=True)


def trial(tool, args, source, output, ok, stdout):
    output.write_bytes(SENTINEL)
    original = source.read_bytes()
    reply = run(tool,*args,"--output",output,source)
    assert reply.returncode == int(not ok) and reply.stdout == stdout, reply
    assert source.read_bytes() == original
    assert output.read_bytes() == (original if ok else SENTINEL)


def repeats(work, before, after, cpp):
    for arch in ARCHES:
        source = ROOT / "tests/no-rpath-prebuild" / ("no-rpath-" + arch)
        first = work / arch
        assert run(before,"--set-rpath",PATH,"--output",first,source).returncode == 0
        again = work / "again"
        assert run(after,"--set-rpath",PATH,"--output",again,source).returncode == 0
        assert again.read_bytes() == first.read_bytes()
        lines = run(cpp,"--print-rpath","--print-needed",first).stdout
        assert lines.startswith((PATH + "\nlibc.so.").encode())
        for tool in (before,after,cpp):
            ok = tool != before or arch in ("amd64","kfreebsd-amd64")
            trial(tool,["--set-rpath",PATH],first,again,ok,b"")
            trial(tool,["--print-rpath","--print-needed","--set-rpath",PATH],first,again,ok,
                  lines if ok else (PATH + "\n").encode())


def library(work, before, after, cpp, clang):
    src = work / "libfixed.so"
    subprocess.run([clang,"--target=i386-linux-gnu","-nostdlib","-shared","-fPIC","-fuse-ld=lld",
        "-Wl,--hash-style=both,-soname,libfixed.so,-rpath,A","-x","c","-","-o",src],
        input=b"int answer(void) { return 42; }",check=True)
    reader = ROOT / "research/compact-editor/armhf-interpreter-prefix/joint-placement/symbol-relocations.py"
    raw, width, endian, off, stride, shape, sections = runpy.run_path(str(reader))["table"](src)
    assert (width,endian) == (4,"<")
    index, row = sections[".comment"]
    dynamic, _ = sections[".dynamic"]
    _, strings = sections[".dynstr"]
    pool = raw[strings[4]:strings[4]+strings[5]]
    out, linked = work/"out", work/"linked.so"
    for flag, name in [("soname","libfixed.so"), ("rpath","A")]:
        same = ["--print-"+flag,"--set-"+flag,name]
        lines = (name + "\n").encode()
        for tool in (before,after,cpp):
            trial(tool,same,src,out,tool != before,lines)
        # The .dynamic section's sh_link alone elects the second string table.
        # Its append is disjoint from all old file-backed sections.
        for change in (False, True):
            data = bytearray(raw)
            struct.pack_into(shape,data,off + index*stride,row[0],3,0,0,len(data),len(pool),0,0,1,0)
            struct.pack_into("<I",data,off + dynamic*stride + 24,index)
            alt = bytearray(pool)
            if change:
                alt[pool.index(name.encode() + bytes(1))] ^= 1
            linked.write_bytes(data + alt)
            assert run(after,"--print-"+flag,linked).stdout == lines
            trial(after,same,linked,out,not change,lines)
        trial(after,["--print-"+flag,"--set-"+flag,"different"],src,out,False,lines)
    # A change of mode can change provider selection without changing the name.
    trial(after,["--print-rpath","--force-rpath","--set-rpath","A"],src,out,False,b"A\n")


def compare_programs(theory):
    old = subprocess.check_output(["git","-C",ROOT,"show","5b49dbd56:theory/ElfTheory/Addition.lean"],text=True)
    old_first = subprocess.check_output(["git","-C",ROOT,"show","5b49dbd56:theory/ElfTheory/FirstPath.lean"],text=True)
    proof = ROOT / "research/compact-editor/armhf-interpreter-prefix/joint-placement/FixedAssignmentCompat.lean"
    code = proof.read_text()
    for start, end in [("def changesSoname?","def setSoname?"), ("def setSoname?","theorem soname_unchanged"),
                       ("def pathAction?","def changesPath?"), ("def setPath?","theorem writePath_from")]:
        at = old.index(start)
        assert old[at:old.index(end,at)].strip() in code
    body = old_first.split("def set? (",1)[1].split("theorem set_from",1)[0].split("\n",1)[1].strip()
    assert body.replace("Addition.setPath?", "setPath?").replace("choose?", "FirstPath.choose?").replace(
        "Plan.output","FirstPath.Plan.output") == code.split("def oldFirst? (",1)[1].split(
        "private theorem",1)[0].split(":=",1)[1].strip()
    subprocess.run(["lake","env","lean","-DwarningAsError=true",proof],cwd=theory,check=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("before","candidate","reference"):
        ap.add_argument(arg,type=Path)
    ap.add_argument("--proof",type=Path, help="built theory directory for all-input comparison against the old sources")
    ap.add_argument("--clang",default="clang",help="clang and sibling lld supporting target i386-linux-gnu")
    args = ap.parse_args()
    tools = [p.resolve() for p in (args.before,args.candidate,args.reference)]
    if args.proof:
        compare_programs(args.proof.resolve())
    with TemporaryDirectory(prefix="patchelf-fixed-assignment-") as tmp:
        work = Path(tmp)
        repeats(work,*tools)
        library(work,*tools,args.clang)
