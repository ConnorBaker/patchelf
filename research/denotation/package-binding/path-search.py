"""Compare GNU search before and after ordinary SET on the same versioned requester."""
import ctypes as c
import os
from pathlib import Path
import runpy
import subprocess as sp
import sys
import tempfile

import compare
from native import locate

HERE = Path(__file__).resolve().parent
FIX = runpy.run_path(str(HERE / "version-index.py"))
COMPILE = runpy.run_path(str(HERE / "symbol-rename.py"))["compile_cached"]
SONAME = "libhiapi.so"
def guest(file, mode, provider):
    handle = c.CDLL(file, mode=int(mode))
    base = locate(c.cast(handle.answer,c.c_void_p)).base
    calls = [handle.second_need(),handle.answer()]
    values = [c.c_void_p.from_address(base + slot).value for slot in (0x20000,0x20008)]
    objects = [locate(ptr) for ptr in values]
    assert all(Path(os.fsdecode(obj.fname)).samefile(provider) for obj in objects)
    print(*(ptr - obj.base for ptr,obj in zip(values,objects)), *calls)


PROBE = """
import GnuProvider
open PackageBinding
namespace PackageBinding.ElfInput
open private withSearch from ElfInput

-- A present empty RUNPATH ignores both an unusable RPATH index and an earlier RUNPATH.
#guard (withSearch (fun k => if k == 29 then [900,0] else if k == 15 then [901] else [])
  (ByteArray.mk #[0]) (fun _ path => pure path)).toOption == some ⟨[],false⟩
end PackageBinding.ElfInput

#eval show IO Unit from do
  let request := fun file => do return ← IO.ofExcept (ElfInput.readSlots (← IO.FS.readBinFile file) [0x20000,0x20008])
  let original ← request "source.so"
  let run ← request "modern"
  let legacy ← request "forced"
  unless original.path == ⟨["$ORIGIN/old".toUTF8],true⟩ && run == setRunpath ["$ORIGIN/new".toUTF8] original &&
      legacy == {run with path := ⟨run.path.dirs,true⟩} do throw (IO.userError "path, slots or version requirements changed")
  let owner := "libhiapi.so".toUTF8
  let dirs := ["old","new","env"]
  let providers ← dirs.mapM fun dir => do
    let raw ← IO.FS.readBinFile (System.FilePath.mk dir / "libhiapi.so")
    unless (← IO.ofExcept (ElfInput.soname raw)) == some owner do throw (IO.userError "wrong object")
    return (← IO.ofExcept (GnuProvider.labels raw), ← IO.ofExcept (GnuProvider.read raw (original.imports.map Import.symbol)))
  for p in [original,run,legacy] do
    for (env,rs) in [([],[]),(["environment".toUTF8],[]),(["environment".toUTF8],[⟨1,[owner]⟩])] do
      let w : World Nat Nat := {
        before := env, after := [], resident := rs, object := id, scope := (·.map Prod.snd)
        openAt := fun d n => if n == owner then ["$ORIGIN/old".toUTF8,"$ORIGIN/new".toUTF8,"environment".toUTF8].idxOf? d else none
        advertises := fun o v => (providers[o]?.map (·.1.any fun (_,name) => name == v)).getD false
        definition := fun o s v => do
          let (_,entries) ← providers[o]?
          return (← GnuProvider.winner (GnuProvider.named entries s) (.explicit v)).value }
      let bs ← IO.ofExcept ((interpret w p).mapError (toString ∘ repr))
      unless bs.length == 2 && bs.all (fun b => b.named == b.defining) do throw (IO.userError "expected two bindings")
      IO.println (String.intercalate " " (bs.map fun b => toString b.defining ++ ":" ++ toString b.value))
"""


def check(work, editor):
    original, _ = FIX["prepare"](work)
    src = work / "source.so"
    src.write_bytes(original)
    for role, add in (("new", 10), ("env", 20)):
        (work / role).mkdir(exist_ok=True)
        code = (work / "provider.c").read_text().replace("return 35;", f"return {35+add};").replace("return 61;", f"return {61+add};")
        sp.run(["cc", "-fPIC", "-shared", "-nostdlib", "-Wl,--hash-style=gnu,-soname," + SONAME,
                "-Wl,--version-script=" + str(work / "versions"), "-x", "c", "-", "-o", work / role / SONAME],
               input=code, text=True, check=True)
    outs = [src]
    for label, flags in (("modern", []), ("forced", ["--force-rpath"])):
        dst = work / label
        reply = sp.check_output([editor, "--print-rpath", *flags, "--set-rpath", "$ORIGIN/new", "--output", dst, src])
        assert reply == b"$ORIGIN/old\n"
        outs.append(dst)
    (work / "Probe.lean").write_text(PROBE)
    (work / "GnuProvider.lean").write_bytes((HERE / "GnuProvider.lean").read_bytes())
    env = COMPILE(work)
    def lean(*args):
        proc = sp.run([compare.SDK / "lean", "-DwarningAsError=true", *args], cwd=work, env=env, text=True, stdout=sp.PIPE)
        if proc.returncode:
            raise RuntimeError(proc.stdout)
        return proc.stdout
    lean("-o", "GnuProvider.olean", "GnuProvider.lean")
    rows = iter(lean("Probe.lean").splitlines())
    clean = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    for file, targets in zip(outs, ((0, 0, 1), (1, 2, 1), (1, 1, 1)), strict=True):
        for i, target in enumerate(targets):
            prediction = [tuple(map(int, item.split(":"))) for item in next(rows).split()]
            assert [o for o, _ in prediction] == [target] * 2, prediction
            expected = [off for _, off in prediction] + [61 + 10*target, 35 + 10*target]
            provider = work / ["old","new","env"][target] / SONAME
            process = clean | ({"LD_LIBRARY_PATH": str(work / "env")} if i else {})
            if i == 2:
                process["LD_PRELOAD"] = str(work / "new" / SONAME)
            for mode in (os.RTLD_LAZY, os.RTLD_NOW):
                output = sp.check_output([sys.executable, "-B", __file__, "guest", file, str(mode), provider], env=process, text=True)
                assert list(map(int, output.split())) == expected, (file, output, expected)
            print(file.name, i, provider.parent.name, *expected)
    assert next(rows, None) is None


if __name__ == "__main__":
    if sys.argv[1:2] == ["guest"]:
        guest(*sys.argv[2:])
    else:
        with tempfile.TemporaryDirectory(prefix="elf-direct-order-") as work:
            check(Path(work), Path(sys.argv[1]).resolve())
