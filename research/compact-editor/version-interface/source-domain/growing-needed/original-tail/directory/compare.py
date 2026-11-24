"""Emit a kernel refolding check of both entire ordinary definitions."""
from pathlib import Path
import subprocess
import sys

repo, rev = sys.argv[1:]
def source(module, name, end):
    data = subprocess.check_output(["git", "-C", repo, "show", f"{rev}:editor/Editor/{module}.lean"], text=True)
    return data[data.index(name):data.index(end, data.index(name))].strip()
tail = source("Header", "def readableTail?", "structure TableSpec")
old = "[f.putWord load.base (f.rowSize true) size, f.putWord load.base f.memorySize size]"
assert tail.count(old) == 1
pool = source("Dynamic", "private def poolFields", "private def tailPool?")
begin = pool.index("[f.putWord v.strtab.base")
end = pool.index("f.putWord v.pointer.operand", begin)
print("import TypedRows\nimport Editor.Dynamic\nimport Batteries.Tactic.OpenPrivate\nopen Editor Header Dynamic")
print("open private Image Image.strtab Image.pointer Image.length Image.ss Image.dynamic Row.operand require poolFields from Editor.Dynamic")
print(tail.replace("readableTail?", "typedTail").replace(old, "TypedRows.loadFields f (TypedRows.enlarge load size)"))
changed = (pool[:begin].replace("poolFields", "typedPool").replace(": E Writes", ": Except String Writes") +
      "TypedRows.stringFields f (TypedRows.relocate v.strtab pos va size) ++ [" + pool[end:])
for field in ("pointer", "length"):
    changed = changed.replace(f"v.{field}.operand", f"(Row.operand (Image.{field} v))")
for field in ("strtab", "ss", "dynamic"):
    changed = changed.replace(f"v.{field}", f"(Image.{field} v)")
print(changed)
print("theorem sameTail : typedTail = readableTail? := rfl")
print("theorem sameFields : typedPool = poolFields := rfl")
print("#print axioms sameTail\n#print axioms sameFields")
