"""Recompile the live singleton's frozen definitions in the proposed parameterized representation."""
from argparse import ArgumentParser
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
root = here.parents[3]
source = Path("theory/ElfTheory/FirstPath.lean")
revision = "393c467df67800548f48647a5fd5a41e1f33c4c1"


def between(text, start, end):
    at = text.index(start)
    return text[at:text.index(end, at)]


def decl(text, start):
    at = text.index(start)
    body = text.index("\n", at) + 1
    stop = re.search(r"^(?:(?:private |protected )?(?:def |abbrev |theorem |instance |structure )|/--|end )",
                     text[body:], re.MULTILINE)
    assert stop
    return text[at:body + stop.start()].strip() + "\n\n"


def check_source(trial):
    old = subprocess.check_output(["git", "-C", root, "show", f"{revision}:{source}"]).decode()
    new = (trial / source).read_text()
    # Leaf computations used by the old and new calculation must have identical definitions.
    for fn in ["def terminal ", "def decoded ", "def labelDirectory ", "private def pool? ",
               "def sharedMap? ", "def preservesMap ", "def original? "]:
        assert decl(old, fn) == decl(new, fn), fn
    projections = re.findall(r"^(?:def|abbrev) Plan\.(\w+) ", old, re.MULTILINE)
    choices = "|".join(sorted(projections, key=len, reverse=True))

    def legacy(text):
        text = re.sub(r"\bp\.(" + choices + r")\b", lambda m: "(old_" + m[1] + " p)", text)
        return re.sub(r"\bPlan\.(" + choices + r")\b", lambda m: "old_" + m[1], text)

    model = "import ElfTheory.FirstPath\nnamespace ElfTheory.FirstPath.Compatible\nopen Editor Editor.Header\n"
    record = between(old, "structure Plan ", "theorem Plan.last_offset")
    model += record.replace("structure Plan ", "structure FrozenPlan ")
    fields = re.findall(r"^  (\w+) :", record, re.MULTILINE)
    for fn, before, after in [("freeze", "Plan", "FrozenPlan"), ("thaw", "FrozenPlan", "Plan")]:
        model += f"def {fn} (p : {before} src name) : {after} src name := ⟨" + ",".join("p." + f for f in fields) + "⟩\n"
    model += "example (p : Plan src name) : thaw (freeze p) = p := rfl\n"
    model += "example (p : FrozenPlan src name) : freeze (thaw p) = p := rfl\n"
    for name in projections:
        header = re.search(r"^(?:def|abbrev) Plan\." + name + " ", old, re.MULTILINE)
        model += legacy(decl(old, header.group()))
        if name == "Matches":
            model += "example (p : Plan src name) (f : Removal.Original p.output true) : old_Matches p f = p.Matches f := rfl\n"
        else:
            model += f"example (p : Plan src name) : old_{name} p = p.{name} := rfl\n"
    model += legacy(decl(old, "instance (p : Plan src name)"))
    for start, end in [("private def regions", "/-- Every original pathname reader"),
                       ("abbrev Result", "theorem candidate_from"),
                       ("def choose?", "theorem choose_publishes"), ("def set?", "theorem set_from")]:
        model += legacy(between(old, start, end))
    return model + """
set_option maxHeartbeats 4000000 in
theorem same (src name : ByteArray) (force : Bool) : set? src name force = FirstPath.set? src name force := by rfl
end ElfTheory.FirstPath.Compatible
"""


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("trial", type=Path)
    args = parser.parse_args()
    trial = args.trial.resolve()
    with TemporaryDirectory(prefix="elf-released-singleton-") as tmp:
        model = Path(tmp) / "Compatible.lean"
        model.write_text(check_source(trial))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", model], cwd=trial / "theory", check=True)
        print(f"Checked {len(model.read_text().splitlines())} Lean lines / {model.stat().st_size} bytes")
