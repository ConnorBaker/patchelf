"""Generate and check the pre/post refactor equations under the compiled overlay."""
from pathlib import Path
import subprocess
import sys

root, directory, lean = map(Path, sys.argv[1:4])
typed = sys.argv[4:] == ["--typed-payload"]
base = "0fd63f70c"


def before(module):
    return subprocess.check_output(
        ["git", "-C", root, "show", f"{base}:theory/ElfTheory/{module}.lean"], text=True)


def check(filename, text):
    (directory / filename).write_text(text)
    subprocess.run([lean, "-DwarningAsError=true", filename], cwd=directory, check=True)


old = before("RelocationTargets").replace("import ElfTheory.NeededRead", "import ElfTheory.RelocationTargets")
old = old.replace("namespace ElfTheory.RelocationTargets", "namespace ElfTheory.BeforeRelocation")
old = old.replace("end ElfTheory.RelocationTargets", """theorem same : @reading = @RelocationTargets.reading := rfl
#print axioms same
end ElfTheory.BeforeRelocation""")
check("PriorRelocation.lean", old)

old = before("FirstPath")


def section(start, stop):
    return old[old.index(start):old.index(stop, old.index(start))]


binding = section("def bind? ", "/-- Every original pathname")
binding = binding.replace("def bind? ", "def legacyBind? ")
binding = binding.replace("⟨o,pool,labels,elected,names,named,tail,last,idx,pos,loc,term,writes,[]⟩",
                          "⟨⟨o,pool,labels,elected,names,named,tail,last,idx,pos,loc,writes⟩,term,[]⟩")
selection = (section("def candidate?", "theorem candidate_from") +
             section("def choose?", "theorem choose_publishes") + section("def set?", "theorem set_from"))
for name in ["bind?", "candidate?", "findAt?", "attempts", "choose?", "set?"]:
    selection = selection.replace(name, "legacy" + name[0].upper() + name[1:])
proof = Path(__file__).with_name("BackingMigration.lean.inc").read_text()
if typed:
    # The migrated Plan stores a proof about the actual source bytes it will install.
    # original_width shows that this dependent cast is available for every elected pool.
    widths = Path(__file__).with_name("BackingWidth.lean.inc").read_text()
    cast = """  let here ← if width : (pool.file.bytes src ++ name.push 0).size = pool.file.len+name.size+1 then
    some (width ▸ loc : ExtendedLoad.Offer src o.root.programs idx pos (pool.file.bytes src ++ name.push 0).size) else none
"""
    binding = widths + binding.replace("  let va := loc.va", cast + "  let va := loc.va")
    binding = binding.replace("last,idx,pos,loc,writes", "last,idx,pos,here,writes")
    proof = proof.replace("theorem numeric ", "set_option maxHeartbeats 1600000 in\ntheorem numeric ")
    cases = proof.index("  simp only [legacyBind?")
    original = proof[cases:].strip().replace("\n", "\n  ")
    original = original.replace("backing?,Option", "backing?,width,ite_true,cast_va,cast_writes, Option")
    proof = (proof[:cases] + "  by_cases width : (pool.file.bytes src ++ name.push 0).size = pool.file.len+name.size+1\n"
             + "  · " + original + "\n  · simp only [legacyBind?,bind?,width,dite_false,Option.bind_eq_bind,Option.bind_none]\n")
equality = """theorem set_same (src name : ByteArray) (force : Bool) :
    legacySet? src name force = set? src name force := by
  simp only [legacySet?,set?,legacyChoose?,choose?,legacyAttempts,attempts,
    legacyFindAt?,findAt?,legacyCandidate?,candidate?,numeric]
#print axioms set_same
"""
new = (directory / "ElfTheory/FirstPath.lean").read_text()
check("PriorBind.lean", new.replace("end ElfTheory.FirstPath", "set_option linter.unusedSimpArgs false\n" +
      binding + proof + selection + equality + "end ElfTheory.FirstPath"))
