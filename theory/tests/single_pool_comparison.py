"""Check the historical fixed-layout constructor and the whole-file replacement policy."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import subprocess

THEORY = Path(__file__).resolve().parents[1]
BASELINE = "82e7830bd9a868529518fbbf7e17d330a49ce3f5"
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
        replay.write_text("import ElfTheory.Replacement\n" + ordinary + """
example (src : ByteArray) (sub : ByteArray → ByteArray) :
    ElfTheory.OriginalReplacement.edit? src sub = ElfTheory.Replacement.edit? src sub := rfl
""")
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", replay], cwd=THEORY, check=True)
    print(f"Single-pool equality at fixed layout: {BASELINE} and {hashlib.sha256(current.encode()).hexdigest()}")


if __name__ == "__main__":
    check()
