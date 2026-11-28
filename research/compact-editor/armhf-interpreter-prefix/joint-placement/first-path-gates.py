"""Audit the 16 official interpreter and first-RUNPATH inputs at dc2ab44a3.

Run from a built checkout with its Lean SDK on PATH. The diagnostic substitutes
the declared-object part of the source license for the full license in a temporary
copy of FirstPath.bind?. That ablation cannot justify publication. It never writes
an ELF. The native comparisons use unchanged executables with their original
licenses. Each successful diagnostic reads the proposed bytes through
Removal.original? and the complete FirstPath.Plan.Matches. The "fixed kernel"
column runs Interpreter.edit? separately, and "counted" reads the resulting
.interp section through its own declared extent.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
THEORY = ROOT/"theory"
FIXTURES = sorted((ROOT/"tests/no-rpath-prebuild").glob("no-rpath-*"))
PATH = "/foo:/bar:/xxxxxxxxxxxxxxx"
INTERP = "/lib/ld-linux-aarch64.so.1"
POSITIVE = {"amd64", "kfreebsd-amd64", "mips", "mipsel"}
STARTUP = {"alpha", "ia64", "powerpc"}
BUDGET = "pie-powerpc"
BIND = "theory/ElfTheory/FirstPath.lean"
SOURCE_SHA = "73a7a0750d3077846ce2316c92bc469ec76974e28053e0533e5213c8668de3e9"


def diagnostic(work):
    raw = subprocess.check_output(["git","show","dc2ab44a3:"+BIND], cwd=ROOT)
    assert sha256(raw).hexdigest() == SOURCE_SHA and (ROOT/BIND).read_bytes() == raw
    text = raw.decode()
    begin = text.index("private def regions")
    body = text[begin:text.index("/-- Every original pathname reader",begin)]
    body = body.replace("private def regions", "private def inspectedRegions").replace("regions writes","inspectedRegions writes")
    body = body.replace("def bind? (src", "def diagnose (skipRelocations : Bool) (src")
    body = body.replace("  guard (pos-src.size", '  dbg_trace "padding {pos-src.size} {2 * g.pages.foldl max 0}"\n  guard (pos-src.size')
    old = "    else Removal.subscribers? src g o.rows targets"
    assert body.count(old) == 1
    body = body.replace(old, '''    else do
      let obs := ((PoolUses.objectsFor targets src.size g.programs g.sections g.f o.rows).run.run src).toOption
      let relocs := RelocationTargets.protect? src g.f g.machine g.programs o.rows g.runtime
      dbg_trace "readers {obs.isSome} {relocs.isSome}"
      if skipRelocations then obs.map (fun os => os.flatMap (fun (_,xs) => xs.map Prod.fst))
      else Removal.subscribers? src g o.rows targets''')
    body = body.replace("  let rowReads ←", '  dbg_trace "begin startup"\n  let rowReads ←')
    body = body.replace("  let foreignSections :=", '  dbg_trace "passed startup"\n  let foreignSections :=')
    main = '''
end ElfTheory.FirstPath
open ElfTheory Editor Editor.Header
def main (args : List String) : IO Unit := do
  let name := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let target := "/lib/ld-linux-aarch64.so.1".toUTF8
  for path in args.drop 1 do
    let src ← IO.FS.readBinFile path
    let file : Vector UInt8 src.size := ⟨src.data,rfl⟩
    let kernel := Interpreter.edit? file target.data.toList
    let counted := kernel.any fun out =>
      let bytes := ByteArray.mk out.toArray
      ((Section.named? bytes ".interp".toUTF8).toOption.join.map (fun s => s.file.bytes bytes)) == some (target.push 0)
    let skip := args.head? == some "skip"
    IO.eprintln s!"FILE {path.splitOn "/" |>.getLast!}"
    let some (o,pool) := FirstPath.original? src name | throw <| IO.userError "no original role election"
    let len := pool.file.len+name.size+1
    let mut offered := 0
    let mut success := false
    for idx in [:o.root.programs.size] do
      let some pos := ExtendedLoad.start? src o.root.programs idx pool.alignment len | continue
      let some loc := ExtendedLoad.offer? src o.root.programs idx pos len | continue
      offered := offered + 1
      let checked := FirstPath.diagnose skip src name o pool loc []
      unless skip || checked.isSome == (FirstPath.bind? src name o pool loc []).isSome do
        throw <| IO.userError "trace differs from production"
      if let some p := checked then
        success := p.permitted && (Removal.original? p.output true).any (fun f => decide (p.Matches f))
    IO.eprintln s!"answers {offered} {success} {kernel.isSome} {counted}"
'''
    program = work/"Gates.lean"
    program.write_text("import ElfTheory.FirstPathPublication\nimport ElfTheory.Interpreter\nnamespace ElfTheory.FirstPath\nopen Editor Editor.Header\n"+body+main)
    for mode in ("all","skip"):
        result = subprocess.run(["lake","env","lean","--run",program,mode,*FIXTURES],cwd=THEORY,capture_output=True,text=True)
        if result.returncode:
            raise SystemExit(result.stdout + result.stderr)
        records = result.stderr.split("FILE no-rpath-")[1:]
        assert len(records) == 16
        for record in records:
            arch, *trace = record.strip().splitlines()
            offers, fresh, kernel, counted = next(t.split()[1:] for t in trace if t.startswith("answers "))
            assert int(offers) == 1 and counted == "false"
            assert (kernel == "true") == (arch in {"amd64","kfreebsd-amd64",BUDGET})
            assert (fresh == "true") == (arch in POSITIVE if mode == "all" else arch not in STARTUP | {BUDGET})
            if arch == BUDGET:
                assert "padding 16905120 131072" in trace and "begin startup" not in trace
            elif arch not in POSITIVE:
                assert "readers true false" in trace
                assert ("begin startup" in trace) == (mode == "skip")
                assert ("passed startup" in trace) == (mode == "skip" and arch not in STARTUP)
            print(mode, arch, "fresh", fresh, "fixed kernel", kernel, "counted", counted)


def commands(work):
    selected, broad = [ROOT/p/".lake/build/bin"/exe for p,exe in [("theory","patchelf-theory"),("editor","patchelf")]]
    assert sha256(selected.read_bytes()).hexdigest() == "e5903e52fdca4c1aeea5a103dcbc612be76b50dae0aebf14475192547f744b7d"
    assert sha256(broad.read_bytes()).hexdigest() == "e614e3c5ad5e32adce96c80d492f264fdf317353f096804a1158806446835a4d"
    def edit(tool, args, src, dest):
        dest.write_bytes(b"previous output")
        rc = subprocess.run([tool,*args,"--output",dest,src],capture_output=True).returncode
        if rc:
            assert dest.read_bytes() == b"previous output"
        return rc == 0
    for src in FIXTURES:
        arch = src.name.removeprefix("no-rpath-")
        page = [] if arch == BUDGET else ["--page-size","4096"]
        it, path = ["--set-interpreter",INTERP], ["--set-rpath",PATH]
        mid, out = work/"interp", work/"result"
        assert not edit(selected,it,src,out) and edit(selected,path,src,out) == (arch in POSITIVE)
        assert edit(broad,page+path,src,out)
        assert not edit(selected,page+it+path,src,out) and edit(broad,page+it+path,src,out)
        if arch == BUDGET:
            assert out.stat().st_size == src.stat().st_size == 68704
        assert edit(broad,page+it,src,mid)
        stage = edit(selected,path,mid,out)
        assert stage == (arch in {"amd64","kfreebsd-amd64"})
        if stage:
            roles = subprocess.check_output([broad,"--print-interpreter","--print-rpath","--print-needed",out]).splitlines()
            assert roles[:2] == [INTERP.encode(),PATH.encode()] and b"libc.so" in roles[2]
        print("public", arch, "path singleton", arch in POSITIVE, "broader interpreter then selected bare path", stage)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-first-role-gates-") as directory:
        diagnostic(Path(directory))
        commands(Path(directory))
