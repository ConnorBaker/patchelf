"""Compare a public symbol rename with the package interpretation at the original GOT slots."""
import ctypes as C
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

from compare import ELECTION, HERE, MODEL, READER, SDK, WORLD, facts, lean_list, n, package
from metadata import client, headers, provider
from native import EDITOR, REPO, locate

SOURCES = REPO / "research/production-cli-parity/runtime-path-stop/version-symbol-association"
PROBE = """
def renameApi (s : Name) := if s == "api".toUTF8 then "kit".toUTF8 else s
def realm := world [(("$ORIGIN/new".toUTF8, "libhiapi.so".toUTF8),0)] [] []
def renamed o (i : Import) := changed.lookup (o,i.symbol,i.version)
private theorem admitted : SymbolCorrespondence realm original renameApi renamed := by
  unfold SymbolCorrespondence
  decide +kernel
example : interpret realm original = interpret {realm with definition := renamed} (renameSymbols renameApi original) :=
  interpret_renameSymbols realm original renameApi renamed admitted
example : ¬SymbolCorrespondence realm original renameApi realm.definition := by unfold SymbolCorrespondence; decide +kernel
def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "expected original and renamed client")
  let read := fun file => do return ← IO.ofExcept (ElfInput.readSlots (← IO.FS.readBinFile file) sites)
  let old ← read src
  let new ← read dst
  unless old == original && new == renameSymbols renameApi old do throw (IO.userError "original slot correspondence")
  let after := {realm with definition := renamed}
  for (w,p) in [(realm,old),(after,new)] do
    unless (interpret w p).toOption == some (offsets.map (Binding.mk "provider" "provider")) do
      throw (IO.userError "actual package binding differs")
  for (w,p) in [(realm,new),(after,old)] do
    unless (interpret w p matches .error .missingSymbol) do throw (IO.userError "expected failed symbol lookup")
"""


def declarations(lib):
    desc = provider(lib)
    assert not headers(lib)["NEEDED"]
    handle = C.CDLL(lib, mode=os.RTLD_NOW)
    lookup = C.CDLL(None).dlvsym
    lookup.argtypes, lookup.restype = [C.c_void_p, C.c_char_p, C.c_char_p], C.c_void_p
    declared = {(s, v): value for s, v, value in desc["definitions"]}
    for s in ("api", "kit", "anchor"):
        for v in ("VERS_1", "VERS_2"):
            at = lookup(handle._handle, s.encode(), v.encode())
            if at:
                origin = locate(at)
                assert Path(os.fsdecode(origin.fname)).samefile(lib)
            assert (at - origin.base if at else None) == declared.get((s, v))
    return desc


def compile_cached(root, provider=False):
    paths = [root] + [p / ".lake/build/lib/lean" for p in
                      (REPO / "editor/proofs", REPO / "editor", REPO / "editor/proofs/.lake/packages/batteries")]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    sources = [ELECTION, MODEL, READER]
    if provider:
        sources.append(HERE / "GnuLookup.lean")
    for source in sources:
        shutil.copyfile(source, root / source.name)
        sp.run([SDK / "lean", "-DwarningAsError=true", "-o", source.stem + ".olean", source.name], cwd=root, env=env, check=True)
    return env


def check(root):
    before, staged, moved = (root / n for n in ("original", "staged", "moved"))
    for p in (before, staged):
        (p / "new").mkdir(parents=True)
    lib = Path("new/libhiapi.so")
    mapping = root / "map"
    mapping.write_text("api kit\n")
    sp.run(["cc", "-shared", "-fPIC", "-nostdlib", "-Wl,--version-script=" + str(SOURCES / "api.map"),
            "-Wl,-soname,libhiapi.so", SOURCES / "api.c", "-o", before / lib], check=True)
    for v in ("VERS_1", "VERS_2"):
        src = root / (v + ".c")
        src.write_text((SOURCES / "consumer.c").read_text().replace("api@VERS_1", "api@" + v))
        sp.run(["cc", "-shared", "-fPIC", "-nostdlib", "-Danswer=call", "-Dsecond_need=retained", "-Wl,--hash-style=both",
                "-Wl,--enable-new-dtags,-rpath,$ORIGIN/new", "-L" + str(before / "new"),
                src, "-lhiapi", "-o", before / (v + ".so")], check=True)
    for f in (lib, Path("VERS_1.so"), Path("VERS_2.so")):
        sp.run([EDITOR, "--rename-dynamic-symbols", mapping, "--output", staged / f, before / f], check=True)
    staged.rename(moved)
    old, new = [declarations(p / lib) for p in (before, moved)]
    assert (old["soname"], old["versions"]) == (new["soname"], new["versions"])
    env = compile_cached(root)
    for v, call in (("VERS_1", 35), ("VERS_2", 88)):
        original, changed = [p / (v + ".so") for p in (before, moved)]
        rows = [client(original, sym) for sym in ("api", "anchor")]
        sites = [r["slot"] for r in rows]
        obs = [next(x for s, ver, x in old["definitions"] if (s, ver) == (r["symbol"], r["version"])) for r in rows]
        imports = lean_list("⟨" + ",".join(n(r[k]) for k in ("owner", "symbol", "version")) + ",false⟩" for r in rows)
        text = ["import ElfInput", "open PackageBinding", *facts({"provider": old}), WORLD,
                facts({"provider": new})[-1].replace("def symbols", "def changed"),
                "def original : Package := { (" + package(rows[0]) + " : Package) with imports := " + imports + " }",
                "def sites : List Nat := " + str(sites), "def offsets : List Nat := " + str(obs), PROBE]
        (root / "Case.lean").write_text("\n".join(text))
        sp.run([SDK / "lean", "-DwarningAsError=true", "--run", "Case.lean", original, changed], cwd=root, env=env, check=True)
        for requester, actual in ((original, before), (changed, moved), (original, moved), (changed, before)):
            matched = requester.parent == actual
            clean = {"PATH": os.defpath} if matched else {"PATH": os.defpath, "LD_LIBRARY_PATH": str(actual / "new")}
            proc = sp.run([sys.executable, "-B", HERE / "versioned-call.py", "--inspect", requester, actual / lib,
                           *map(str, sites)], capture_output=True, text=True, env=clean)
            if matched:
                assert proc.returncode == 0 and list(map(int, proc.stdout.split())) == obs + [call, 99], proc.stderr
            else:
                missing = "kit" if requester == changed else "api"
                assert proc.returncode != 0 and f"undefined symbol: {missing}, version {v}" in proc.stderr, proc.stderr
        print(v, "slots", sites, "provider offsets", obs, "calls", call, 99, "both one-sided edits refused")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="elf-package-symbol-") as tmp:
        check(Path(tmp))
