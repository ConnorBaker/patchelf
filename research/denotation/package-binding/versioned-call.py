"""Two compiler-produced clients with the same observed names and different versioned calls."""
import ctypes
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from compare import WORLD, compile_reader, facts
from metadata import client, functions, provider
from native import locate

ROOT = Path(__file__).resolve().parents[3]
EDITOR = ROOT / "editor/.lake/build/bin/patchelf"
PROBE = """
def main (args : List String) : IO Unit := do
  let a :: b :: dir :: name :: id :: slots := args | throw (IO.userError "missing case data")
  let src ← IO.FS.readBinFile a
  let dst ← IO.FS.readBinFile b
  let x ← IO.ofExcept (Editor.Dynamic.observe src)
  let y ← IO.ofExcept (Editor.Dynamic.observe dst)
  unless x == y do throw (IO.userError "the role/name sequences differ")
  IO.println x.length
  let some k := id.toNat? | throw (IO.userError "invalid object ID")
  let w := world [((dir.toUTF8,name.toUTF8),k)] [] []
  let some sites := slots.mapM String.toNat? | throw (IO.userError "invalid slot")
  unless sites.length == 6 do throw (IO.userError "expected three original call slots per client")
  for (file, watches) in [(src, sites.take 3), (dst, sites.drop 3)] do
    let p ← IO.ofExcept (ElfInput.readSlots file watches)
    let byName ← IO.ofExcept (ElfInput.read file ((["api","left","right"] : List String).map String.toUTF8))
    unless p == byName do throw (IO.userError "an original call slot changed its import")
    let .ok bs := interpret w p | throw (IO.userError "package failed")
    unless bs.all (fun b => b.named == w.object k && b.defining == w.object k) do
      throw (IO.userError "unexpected provider")
    IO.println (String.intercalate " " (bs.map fun b => toString b.value))
"""


def run(*args, cwd=None, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()


def inspect(file, library, slots):
    dso = ctypes.CDLL(file, mode=os.RTLD_NOW)
    base = locate(ctypes.cast(dso.call, ctypes.c_void_p)).base
    positions = []
    for slot in slots:
        target = ctypes.c_void_p.from_address(base + int(slot)).value
        owner = locate(target)
        assert Path(os.fsdecode(owner.fname)).samefile(library)
        positions.append(target - owner.base)
    print(*positions, dso.call(), dso.retained())


def check(root):
    original, staged = root / "source", root / "staged"
    old, new = original / "old", staged / "new"
    old.mkdir(parents=True)
    new.mkdir(parents=True)
    (root / "provider.c").write_text("""
int one(void) {return 35;} int two(void) {return 88;}
int left(void) {return 1;} int right(void) {return 2;}
__asm__(".symver one,api@V1"); __asm__(".symver two,api@@V2");
""")
    (root / "versions.map").write_text("V1 { global: api; left; }; V2 { global: api; right; local: *; } V1;")
    for directory, name in ((old, "libversions.so"), (new, "librevision.so")):
        run("cc", "-fuse-ld=lld", "-shared", "-fPIC", "-nostdlib", "provider.c",
            "-Wl,--version-script=versions.map,-soname," + name, "-o", directory / name, cwd=root)

    for version in ("V1", "V2"):
        (root / "client.c").write_text(f"""
extern int chosen(void), left(void), right(void);
__asm__(".symver chosen,api@{version}");
int retained(void) {{return left() + right();}}
int call(void) {{return chosen();}}
""")
        src = original / (version + ".so")
        run("cc", "-fuse-ld=lld", "-shared", "-fPIC", "-nostdlib", "client.c", "-L" + str(old),
            "-lversions", "-Wl,-rpath,$ORIGIN/old,-soname,client.so", "-o", src, cwd=root)
        run(EDITOR, "--replace-needed", "libversions.so", "librevision.so", "--set-rpath",
            "$ORIGIN/new", "--output", staged / src.name, src)

    probe = root / "Names.lean"
    env, _ = compile_reader(root)
    libraries = {"old": provider(old / "libversions.so"), "new": provider(new / "librevision.so")}
    probe.write_text("\n".join(["import ElfInput", "import Editor.Dynamic", "open PackageBinding",
                                *facts(libraries), WORLD, PROBE]))
    slots = [str(client(original / (version + ".so"), watched=name)["slot"])
             for version in ("V1", "V2") for name in ("api", "left", "right")]
    moved = root / "moved" / "prefix"
    moved.parent.mkdir()
    staged.rename(moved)
    for directory, needed, path in ((original, "libversions.so", "$ORIGIN/old"),
                                    (moved, "librevision.so", "$ORIGIN/new")):
        # Each invocation runs in a fresh namespace with the provider under this root.
        a, b = [directory / (v + ".so") for v in ("V1", "V2")]
        location = path.rsplit("/", 1)[-1]
        answers = run("lean", "--run", probe, a, b, path, needed, str(list(libraries).index(location)), *slots,
                      cwd=root, env=env).splitlines()
        count, *bindings = answers
        assert count == "12", count
        offsets = {(symbol, v): offset for symbol, v, offset in libraries[location]["definitions"]}
        for file, version, expected, enrolled in ((a, "V1", 35, slots[:3]), (b, "V2", 88, slots[3:])):
            for symbol, required in (("api", version), ("left", "V1"), ("right", "V2")):
                obs = client(file, watched=symbol)
                assert (obs["owner"], obs["version"], obs["needed_order"], obs["runpath"]) == (
                    needed, required, [needed], [path]), obs
            expected_offsets = (offsets["api", version], offsets["left", "V1"], offsets["right", "V2"])
            assert bindings.pop(0) == " ".join(map(str, expected_offsets))
            observed = run(sys.executable, "-B", __file__, "--inspect", file,
                           directory / location / needed, *enrolled, env={"PATH": os.defpath})
            assert tuple(map(int, observed.split())) == (*expected_offsets, expected, 3), observed
            indices = {name: idx for _, section, name, idx in functions(file).values() if section == "UND"}
            assert (indices["left@V1"], indices["right@V2"]) == ((2, 3) if version == "V1" else (3, 2))
            print(directory.name, version, "equal name readings", count, "slot offsets and calls", observed)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--inspect"]:
        inspect(sys.argv[2], sys.argv[3], sys.argv[4:])
        sys.exit(0)
    if not shutil.which("ld.lld"):
        sys.exit("Place LLVM ld.lld on PATH.")
    with tempfile.TemporaryDirectory(prefix="patchelf-versioned-call-") as tmp:
        check(Path(tmp))
