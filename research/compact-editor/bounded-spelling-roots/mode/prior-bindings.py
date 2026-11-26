"""Prove prior in-place and relocated row bindings equal on all sources/requests/roles."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

ROOT = Path(__file__).resolve().parents[4]
BASE = "88c50dad0cc833b50bf22f5b4fe61c942e52c19f"
MODULE = "theory/ElfTheory/Addition.lean"

PROOF = """private theorem bind_same {a : Option α} {f g : α → Option β} (h : ∀ x, f x = g x) : a.bind f = a.bind g := by
  cases a <;> simp [h]
set_option maxHeartbeats 1500000 in
theorem previousInput (src : ByteArray) (ns : List ByteArray) (m : Bool) (which : Selection) :
    input? src ns (if m then .relocated else .inPlace) which = previousInput? src ns m which := by
  cases m <;> unfold input? previousInput?
  all_goals
    apply bind_same (a := Removal.original? src)
    intro orig
    apply bind_same (a := (which.read orig).attach)
    rintro ⟨before,known⟩
    apply bind_same (a := Removal.protected? src orig.root orig.rows orig.rows)
    intro held
    apply bind_same
    rintro ⟨stage,o,indices,answers⟩
    by_cases shape : (emit src stage).size = src.size ∧ o.root.named.file = orig.root.named.file ∧
        o.root.runtime.va = orig.root.runtime.va ∧ o.lines = orig.lines ∧ LoadMapping.agrees orig.root.programs o.root.programs
    · simp only [dite_eq_left shape]
      by_cases avail : (which.read o).isSome
      · obtain ⟨xs,read⟩ := Option.isSome_iff_exists.mp avail
        have att := Option.attach_eq_some (which.read o) ⟨xs,read⟩
        by_cases eq : xs = before
        · subst xs; simp [att,read]
        · have no : which.read o ≠ some before := by simpa [read] using eq
          simp [att,no,eq]
      · have no : which.read o = none := by simpa using avail
        have abs := Option.attach_eq_none_iff.mpr no
        simp [abs,no]
    · simp only [dite_eq_right shape]
/-- A previous binding which qualifies under today's enrolled readers still wins outright. -/
def previousChoice? (src : ByteArray) (ns : List ByteArray) (which : Selection) :=
  [false,true].findSome? fun m => (previousInput? src ns m which).bind qualify?

theorem previous_wins (src : ByteArray) (ns : List ByteArray) (which : Selection)
    (p : Plan src ns which) (chosen : previousChoice? src ns which = some p) :
    prepare? src ns which = some p := by
  have earlier : [Binding.inPlace,.relocated].findSome? (fun how => (input? src ns how which).bind qualify?) =
      previousChoice? src ns which := by
    have first : input? src ns .inPlace which = previousInput? src ns false which := previousInput src ns false which
    have second : input? src ns .relocated which = previousInput? src ns true which := previousInput src ns true which
    simp [previousChoice?,List.findSome?_cons,first,second]
  unfold prepare?
  rw [show [Binding.inPlace,.relocated,.fitting] = [Binding.inPlace,.relocated] ++ [.fitting] from rfl,
    List.findSome?_append,earlier,chosen]
  rfl
theorem nonpath (src : ByteArray) (ns : List ByteArray) :
    input? src ns .fitting .needed = none ∧ input? src ns .fitting .soname = none :=
  ⟨rfl,rfl⟩
end ElfTheory.Addition
"""


def check():
    old = subprocess.check_output(["git", "show", f"{BASE}:{MODULE}"], cwd=ROOT, text=True)
    definition = old[old.index("def input?"):old.index("private def Input.writes")]
    definition = definition.replace("def input?", "def previousInput?", 1)
    source = (ROOT / MODULE).read_text() + "\nnamespace ElfTheory.Addition\nopen Editor Editor.Header Editor.Dynamic\n"
    with TemporaryDirectory(prefix="elf-prior-bindings-") as tmp:
        comparison = Path(tmp) / "Comparison.lean"
        comparison.write_text(source + definition + PROOF)
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", comparison],
                       cwd=ROOT / "theory", check=True)


if __name__ == "__main__":
    check()
