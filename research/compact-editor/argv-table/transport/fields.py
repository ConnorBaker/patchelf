"""Emit kernel-checkable migration laws using the two actual Command declarations."""
from pathlib import Path
import re
import sys


legacy_source, current_source = [Path(arg).read_text() for arg in sys.argv[1:]]
flags = {
    "printAbi": "--print-os-abi",
    "printSoname": "--print-soname",
    "printStack": "--print-execstack",
    "printNeeded": "--print-needed",
    "removePath": "--remove-rpath",
    "addDebug": "--add-debug-tag",
}


def command(source):
    return source[source.index("private structure Command where"):source.index("private abbrev CLI")]


assert legacy_source.split("private structure Command where", 1)[0] == current_source.split("private structure Command where", 1)[0]
old_helpers = legacy_source[legacy_source.index("private abbrev CLI"):legacy_source.index("/-- An informational option")]
new_helpers = current_source[current_source.index("private abbrev CLI"):current_source.index("/-- Interpret ordered argv")]
assert old_helpers == new_helpers
legacy_command = command(legacy_source)
original_fields = re.findall(r"^  (\w+) : ", legacy_command, re.M)
current_fields = re.findall(r"^  (\w+) : ", command(current_source), re.M)
field_types = dict(re.findall(r"^  (\w+) : (.+?) := ", legacy_command, re.M))
assert set(original_fields) - set(current_fields) == set(flags)
assert set(current_fields) - set(original_fields) == {"switches"}

parser = legacy_source[legacy_source.index("private def options (c : Command)"):
                       legacy_source.index("private def line ")]
print("namespace Legacy\n\n" + legacy_command + parser + "end Legacy\n")
print("private def Command.legacy (c : Command) : Legacy.Command where")
for field in original_fields:
    value = f'c.switches.contains "{flags[field]}"' if field in flags else f"c.{field}"
    print(f"  {field} := {value}")
print("\n@[simp] private theorem legacy_default : ({} : Command).legacy = ({} : Legacy.Command) := rfl")

for field, key in flags.items():
    print(f"""
@[simp] private theorem legacy_{field} (c : Command) :
    ({{c with switches := c.switches.insert "{key}"}} : Command).legacy = {{c.legacy with {field} := true}} := by
  simp [Command.legacy]""")

for field in current_fields:
    if field != "switches":
        print(f"""
@[simp] private theorem legacy_update_{field} (c : Command) (v : {field_types[field]}) :
    ({{c with {field} := v}} : Command).legacy = {{c.legacy with {field} := v}} := rfl""")

print("\nprivate def represent (c : Legacy.Command) : Command where")
for field in current_fields:
    if field == "switches":
        terms = " ++\n    ".join(
            f'(if c.{flag} then ["{key}"] else [])' for flag, key in flags.items()
        )
        print("  switches := " + terms)
    else:
        print(f"  {field} := c.{field}")
print("""
private theorem legacy_represent (c : Legacy.Command) : (represent c).legacy = c := by
  cases c
  simp [represent, Command.legacy]""")
