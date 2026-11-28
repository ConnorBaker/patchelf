"""Repeat actual fixed setters on the seven first-insertion outputs and an i386 DSO."""
import argparse
import json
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


def relocated(work, source, first, repeated, cpp, kit):
    root = work / "mipsel-root"
    private = root / "foo"
    private.mkdir(parents=True)
    (root / "lib").mkdir()
    (root / "lib/ld.so.1").symlink_to(kit / "ld.so.1")
    (private / "libc.so.6").symlink_to(kit / "libc.so.6")

    def guest(file, expected, search=()):
        for binding in ([], ["-E", "LD_BIND_NOW=1"]):
            reply = subprocess.run([kit / "qemu-mipsel", "-L", root, "-U", "LD_LIBRARY_PATH",
                                    "-U", "LD_BIND_NOW", *search, *binding, file],
                                   capture_output=True, timeout=15)
            assert reply.returncode == expected, reply
            if expected == 0:
                assert (reply.stdout, reply.stderr) == (b"Hello world\n", b""), reply
            else:
                assert reply.stdout == b"" and b"lib-fixed.so.6" in reply.stderr, reply

    guest(source, 0, ["-E", "LD_LIBRARY_PATH=/foo"])
    for file in (first, repeated):
        file.chmod(0o755)
        guest(file, 0)
    final = work / "renamed"
    subprocess.run([cpp, "--replace-needed", "libc.so.6", "lib-fixed.so.6", "--output", final, repeated], check=True)
    final.chmod(0o755)
    assert run(cpp, "--print-interpreter", "--print-rpath", "--print-needed", final).stdout.splitlines() == [
        b"/lib/ld.so.1", PATH.encode(), b"lib-fixed.so.6"]
    alias = private / "lib-fixed.so.6"
    alias.symlink_to(kit / "libc.so.6")
    guest(final, 0)
    alias.unlink()
    guest(final, 127)


def repeats(work, before, after, cpp, kit):
    for arch in ARCHES:
        source = ROOT / "tests/no-rpath-prebuild" / ("no-rpath-" + arch)
        first = work / arch
        assert run(after,"--set-rpath",PATH,"--output",first,source).returncode == 0
        again = work / "again"
        assert run(before,"--set-rpath",PATH,"--output",again,source).returncode == 0
        assert again.read_bytes() == first.read_bytes()
        lines = run(cpp,"--print-rpath","--print-needed",first).stdout
        assert lines.startswith((PATH + "\nlibc.so.").encode())
        for tool in (before,cpp,after):
            ok = tool != before or arch in ("amd64","kfreebsd-amd64")
            trial(tool,["--set-rpath",PATH],first,again,ok,b"")
            trial(tool,["--print-rpath","--print-needed","--set-rpath",PATH],first,again,ok,
                  lines if ok else (PATH + "\n").encode())
        if kit and arch == "mipsel":
            relocated(work, source, first, again, cpp, kit)


def library(work, before, after, cpp, clang):
    src = work / "libfixed.so"
    cc = [clang, "--target=i386-linux-gnu", "-nostdlib", "-shared", "-fPIC", "-fuse-ld=lld", "-Wl,--hash-style=both"]
    subprocess.run([*cc, "-Wl,-soname,libp.so", "-x", "c", "-", "-o", work / "libp.so"],
                   input=b"int p(void) { return 42; }", check=True)
    subprocess.run([*cc, "-Wl,-soname,libfixed.so,-rpath,A,--no-as-needed", "-L" + str(work), "-lp",
                    "-x", "c", "-", "-o", src], input=b"extern int p(void); int answer(void) { return p(); }", check=True)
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
    both = ["--print-soname", "--print-rpath", "--print-needed", "--set-rpath", "A", "--set-soname", "libfixed.so"]
    trial(before, both, src, out, False, b"libfixed.so\n")
    for tool in (after, cpp):
        trial(tool, both, src, out, True, b"libfixed.so\nA\nlibp.so\n")
    trial(after, ["--force-rpath", *both], src, out, False, b"libfixed.so\nA\n")


def pin_proof_sources(theory, proof):
    revision = "39c32eaf35b52f76f648102bc8feba7f15c28e96"

    def check(path, relative):
        expected = subprocess.run(["git", "-C", ROOT, "show", f"{revision}:{relative}"], capture_output=True)
        if expected.returncode or expected.stdout != path.read_bytes():
            raise SystemExit(f"Historical proof requires {relative} from {revision[:9]}")

    check(proof, proof.relative_to(ROOT))
    packages = {"ElfTheory": ("theory", theory), "Editor": ("editor", theory.parent / "editor")}
    for project, base in packages.values():
        config = "lakefile.toml" if project == "theory" else "lakefile.lean"
        for name in [config, "lake-manifest.json", "lean-toolchain"]:
            relative = Path(project) / name
            check(base / name, relative)
    compiler = subprocess.check_output(["lake", "env", "lean", "--githash"], cwd=theory, text=True).strip()
    if compiler != "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a":
        raise SystemExit("Historical proof requires Lean 4.36.0-rc2")
    target = "ElfTheory.FirstPathPublication"
    subprocess.run(["lake", "build", target], cwd=theory, check=True)
    setup = json.loads((theory / ".lake/build/ir/ElfTheory/FirstPathPublication.setup.json").read_text())
    imports = setup["importArts"]
    for module in sorted({target, *imports}):
        package = packages.get(module.partition(".")[0])
        if package:
            project, base = package
            stem = Path(*module.split("."))
            if module in imports and Path(imports[module][0][0]).resolve() != (
                    base / ".lake/build/lib/lean" / stem.with_suffix(".olean")).resolve():
                raise SystemExit(f"Historical proof imports {module} from a different build")
            check(base / stem.with_suffix(".lean"), Path(project) / stem.with_suffix(".lean"))


def compare_programs(theory):
    old = subprocess.check_output(["git","-C",ROOT,"show","5b49dbd56:theory/ElfTheory/Addition.lean"],text=True)
    old_first = subprocess.check_output(["git","-C",ROOT,"show","5b49dbd56:theory/ElfTheory/FirstPath.lean"],text=True)
    proof = ROOT / "research/compact-editor/armhf-interpreter-prefix/joint-placement/FixedAssignmentCompat.lean"
    pin_proof_sources(theory, proof)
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
    print("Kernel-checked the 39c32eaf3 file setters against 5b49dbd56.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("before","candidate","reference"):
        ap.add_argument(arg,type=Path)
    ap.add_argument("--proof",type=Path, help="theory directory with the 39c32eaf3 sources for the historical all-input comparison")
    ap.add_argument("--clang",default="clang",help="clang and sibling lld supporting target i386-linux-gnu")
    ap.add_argument("--mipsel-runtime", type=Path, help="directory containing qemu-mipsel, ld.so.1 and libc.so.6")
    args = ap.parse_args()
    tools = [p.resolve() for p in (args.before,args.candidate,args.reference)]
    if args.proof:
        compare_programs(args.proof.resolve())
    with TemporaryDirectory(prefix="patchelf-fixed-assignment-") as tmp:
        work = Path(tmp)
        repeats(work, *tools, args.mipsel_runtime.resolve() if args.mipsel_runtime else None)
        library(work,*tools,args.clang)
