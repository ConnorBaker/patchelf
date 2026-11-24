"""Price installed NOTE laws using Lean 4.36.0-rc2 and the selected editor interfaces."""
from hashlib import sha256
from pathlib import Path
import os, subprocess, sys, tempfile

here = Path(__file__).resolve().parent
editor = here.parents[4] / "editor"
batteries = Path(sys.argv[1]).resolve()
assert subprocess.check_output(["git","-C",batteries,"rev-parse","HEAD"], text=True).strip() == "4af7237d146261353907b06a01b6f3fc06cfa067"
old = (editor / "Editor/ResolutionView.lean").read_text()
assert sha256(old.encode()).hexdigest() == "01ed7f12e6b5d531344d438a51b15a935c8aa60c887b14b7786e4872d0c539e9"
frozen = (here / "CarrierRows.lean").read_text()
def part(text, start, stop):
    return text[text.index(start):text.index(stop, text.index(start))]

body = part(frozen, "def row (", "def rows") + part(old, "/-- First field elects", "def inspect ")
body += part(frozen, "def denotation", "theorem inspect_eq").replace("def denotation", "def inspect").replace(
    "rows (row src ps) ps.toList", "List.flatten <$> ps.toList.mapM (row src ps)")
body = body.replace("(format src)", "(Header.format src)")
new = old[:old.index("/-- First field elects")] + body + "end Editor.ResolutionNote\n"
laws = part(frozen, "def rows", "private theorem okBind") + part(frozen, "/-- A genuine", "theorem emptyRows").replace(
    "rw [inspect_eq]", "unfold rows at inventory").replace("[denotation,named", "[inspect,named")
laws += part(frozen, "/-- Page mappings", "/-- The original six-row").replace("mapped,okBind,same", "mapped,bind,Except.bind,same")
legacy = part(frozen, "theorem emptyRows", "/-- Page mappings") + part(frozen, "/-- The original six-row", "end CacheRows")
legacy = legacy.replace("    have eq : b = record := by\n      rw [← List.replicate_succ] at hb\n      exact (List.mem_replicate.mp hb).2\n    simpa only [eq,formatEq]",
                        "    rw [← List.replicate_succ] at hb\n    simpa only [(List.mem_replicate.mp hb).2,formatEq]")
prefix = "\nimport Init.Data.List.Monadic\n\nopen Editor Editor.Header Editor.ResolutionNote\nnamespace CacheRows\n\n"
suffix = "end CacheRows\n"

with tempfile.NamedTemporaryFile(prefix="CacheInstall",suffix=".lean") as ticket:
    root = Path(ticket.name)
    temp = root.parent
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (here,editor/".lake/build/lib/lean",batteries/".lake/build/lib/lean"))))
    owned = []
    def build(tag, source):
        name = root.stem + tag
        s, o = temp/(name + ".lean"), here/(name + ".olean")
        with s.open("x") as stream:
            owned.append(s)
            stream.write(source)
        with o.open("xb"):
            owned.append(o)
        result = subprocess.run(["lean","-R",temp,s,"-o",o],env=env,capture_output=True,text=True)
        if result.returncode or "warning:" in result.stdout + result.stderr:
            raise RuntimeError(result.stdout + result.stderr)
        return name
    try:
        product = build("Installed", new)
        header = "import " + product + prefix
        build("Law", header + laws + suffix)
        full = build("Full", header + laws + legacy + suffix)
        point = (here/"InstalledPointwise.lean.in").read_text().replace("INSTALLED_READER", product)
        general = build("Point", point)
        original = build("Frozen", frozen)
        bridge = build("Bridge", "import " + original + "\nopen Editor Editor.Header Editor.ResolutionNote\nnamespace Installed\n" + body +
            "theorem agrees (src : ByteArray) : Editor.ResolutionNote.inspect src = inspect src := CacheRows.inspect_eq src\nend Installed\n")
        audit = build("Audit", f"import {full}\nimport {general}\n")
        for module in (audit, bridge):
            subprocess.run(["leanchecker","--fresh",module],env=env,check=True)
        counts = [len(s.splitlines()) for s in (new,header+laws+suffix,header+laws+legacy+suffix,point)]
        assert counts == [70,43,74,26]
        print("Ordinary, singleton with mapped rows, including historical specialization, Batteries pointwise:", *counts)
    finally:
        for path in reversed(owned):
            path.unlink(missing_ok=True)
