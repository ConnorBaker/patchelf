"""Check the historical fixed-layout constructor and the whole-file replacement policy."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import subprocess
import struct

from needed_wire import fixture
from soname import READERS, sections

THEORY = Path(__file__).resolve().parents[1]
BASELINE = "82e7830bd9a868529518fbbf7e17d330a49ce3f5"
NOMINAL = "3672d3f11316365062968973a3710bc880702704"
MODULE = Path("ElfTheory/NeededPool.lean")

PROOF = """namespace ElfTheory
open Editor.Header
theorem single_pool_eq (src : ByteArray) (l : NeededRead.Layout) (ss : List NeededPool.Slot)
    (f : ByteArray → ByteArray) (w : Area) (keep : List Nat) :
    Baseline.realize? src l ss f w keep = NeededPool.realize? src l ss f w keep := by
  have grant (i : Nat) : Baseline.writable l ss w keep i = NeededPool.writableBy l ss id w keep i := by
    unfold Baseline.writable NeededPool.writableBy
    simp only [Baseline.inside,NeededPool.inside]
    congr 3 <;> first | rfl | (apply List.any_congr rfl; rintro ⟨_,_⟩; rfl)
  have perm := funext grant
  have options (p : NeededPool.Slot) : Baseline.options src l ss f w keep p =
      NeededPool.Family.options src l ss (fun s => ⟨s,l.pool,f⟩) w keep p := by
    unfold Baseline.options NeededPool.Family.options
    rw [perm]
    rfl
  have visit (gs : List NeededPool.Choices) (q : NeededPool.Bytes) : Baseline.visit gs q = NeededPool.visit gs q := by
    induction gs generalizing q with
    | nil => rfl
    | cons g gs ih => simp only [Baseline.visit,NeededPool.visit,ih]
  have select (gs : List NeededPool.Choices) (q : NeededPool.Bytes) : Baseline.select? gs q = NeededPool.select? gs q := by
    simp only [Baseline.select?,NeededPool.select?,visit]
  unfold Baseline.realize? NeededPool.realize? NeededPool.Family.realize?
  rw [funext options,select]
  rfl
end ElfTheory
"""


def source_cases(root):
    _, normal, *_ = fixture(root, "A")
    data = normal.read_bytes()
    ph, sh = READERS["rows"](data)
    alias, short = root / "two-loads", root / "short-section"
    # Two equal LOADs give one effective mapping but no unique nominal owner.
    rows = bytearray(data)
    first = next(pos for pos, p in ph if p[0] == 1)
    stack = next(pos for pos, p in ph if p[0] == 0x6474e551)
    rows[stack:stack+56] = rows[first:first+56]
    alias.write_bytes(rows)
    # End the declared pool at its preceding terminator; keep DT_STRSZ.
    rows = bytearray(data)
    _, at, pool = sections(rows, sh)[b".dynstr"]
    extent = rows[pool[4]:pool[4]+pool[5]]
    struct.pack_into("<Q", rows, at+32, extent.rindex(0, 0, len(extent)-1)+1)
    short.write_bytes(rows)
    return [normal, alias, short]


def check():
    current = (THEORY / MODULE).read_text()
    previous = subprocess.check_output(
        ["git", "-C", THEORY, "show", f"{BASELINE}:theory/{MODULE}"], text=True
    )
    # Both definitions share the current readers. Putting them in one Lean module
    # lets the equality proof refer to each private finite search by its own name.
    imports, body = previous.split("namespace ElfTheory.NeededPool\n", 1)
    baseline = "namespace ElfTheory.Baseline\n" + body.replace("end ElfTheory.NeededPool", "end ElfTheory.Baseline")
    with TemporaryDirectory(prefix="elf-single-pool-comparison-") as tmp:
        replay = Path(tmp) / "Comparison.lean"
        replay.write_text(imports + current + "\n" + baseline + "\n" + PROOF)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", replay], cwd=THEORY, check=True)
        ordinary = subprocess.check_output(
            ["git", "-C", THEORY, "show", "7e3de91ee:theory/ElfTheory/Replacement.lean"], text=True
        ).replace("ElfTheory.Replacement", "ElfTheory.OriginalReplacement")
        # The historical policy used the nominal reader. The selected policy uses effective LOADs.
        former = subprocess.check_output(
            ["git", "-C", THEORY, "show", f"{NOMINAL}:theory/ElfTheory/Replacement.lean"], text=True
        ).replace("ElfTheory.Replacement", "ElfTheory.ComparedReplacement")
        policy = (THEORY / "ElfTheory/Replacement.lean").read_text().replace(
            "ElfTheory.Replacement", "ElfTheory.ComparedReplacement")

        def comparison(source, condition, target, rule):
            bodies = "import ElfTheory.CachedReplacement\n" + ordinary + source[source.index("namespace "):]
            return bodies + f"""
namespace ElfTheory
example (src : ByteArray) (sub : ByteArray → ByteArray)
{condition}    (equal : ∀ l, VersionOwners.route src = some l → l.linkedNamesLen = l.pool.len) :
    OriginalReplacement.edit? src sub = {target}.edit? src sub := by
  change OriginalReplacement.edit? src sub = ComparedReplacement.edit? src sub
  cases route : VersionOwners.route src with
  | none => simp [OriginalReplacement.edit?, OriginalReplacement.apply?, ComparedReplacement.edit?,
      ComparedReplacement.apply?, ComparedReplacement.applyWith?, {rule}route]
  | some l =>
    have same : l.dynamicPool = l.pool := by simp [NeededRead.Layout.dynamicPool, equal l route]
    have held : OriginalReplacement.retained src l sub = ComparedReplacement.retained src l sub := by
      simp [OriginalReplacement.retained, ComparedReplacement.retained, OriginalReplacement.retired,
        ComparedReplacement.retired, same]
    simp [OriginalReplacement.edit?, OriginalReplacement.apply?, ComparedReplacement.edit?,
      ComparedReplacement.apply?, ComparedReplacement.applyWith?, {rule}route, held]

example (src : ByteArray) (sub : ByteArray → ByteArray) (out : ByteArray)
    (fixed : Replacement.edit? src sub = some out) : TableReplacement.edit? src sub = some out :=
  TableReplacement.fixed_success fixed

example (free : Editor.ResolutionNote.marked src = false) (fixed : Replacement.edit? src sub = some out)
    (retains : CachedReplacement.agrees (Editor.ResolutionNote.state src) out) :
    CachedReplacement.edit? src sub = some out := CachedReplacement.uncached free (TableReplacement.fixed_success fixed) retains
end ElfTheory
"""

        replay.write_text(comparison(former, "", "ComparedReplacement", ""))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", replay], cwd=THEORY, check=True)
        condition = "    (shared : VersionOwners.Runtime.route src = VersionOwners.route src)\n"
        replay.write_text(comparison(policy, condition, "Replacement", "shared, ") + """
open ElfTheory
deriving instance DecidableEq for Editor.Header.Area, NeededRead.Ref, NeededRead.Layout

def main (files : List String) : IO Unit := do
  for file in files do
    let src ← IO.FS.readBinFile file
    let nominal := VersionOwners.route src
    let runtime := VersionOwners.Runtime.route src
    IO.println s!"{runtime.isSome} {runtime == nominal} {nominal.any (fun l => l.linkedNamesLen == l.pool.len)}"
""")
        cases = source_cases(Path(tmp))
        checks = subprocess.check_output(["lake", "env", "lean", "-DwarningAsError=true", "--run", replay, *cases],
                                         cwd=THEORY, text=True).splitlines()
        assert checks == ["true true true", "true false false", "true true false"], checks
    print(f"Nominal policies 7e3de91ee and {NOMINAL[:9]} agree at equal bounds.")
    print("The same result holds for the current fixed policy when the nominal and runtime roots also agree.")
    print("For an unmarked original, every fixed success retaining the note observations remains the public choice.")
    print(f"Single-pool equality at fixed layout: {BASELINE} and {hashlib.sha256(current.encode()).hexdigest()}")


if __name__ == "__main__":
    check()
