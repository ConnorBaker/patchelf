"""Split the pinned moveRawPool at its first write; the generated equality is kernel checked."""
from pathlib import Path

def generate(source, dest):
    start = source.index("def moveRawPool ")
    end = source.index("\ndef retainsCounted ", start)
    prefix, tail = source[start:end].split("  let out ← DynamicRows.write src words reads\n")
    prefix = prefix.replace("def moveRawPool ", "def withPlan {α : Type} (k : Plan → Except String α) ").replace("Except String ByteArray := do", "Except String α := do", 1)
    dest.write_text("""import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf
namespace Patchelf.Elf.ClassView.MappedPathSet.PoolSource
structure Plan where
  base : PathNameRole
  area : Span
  address : Nat
  words : StoredNeeded.Words
  reads : List Span
  owners : Array (Nat × Nat × Nat × Nat × Nat)
""" + prefix + """  k ⟨base,area,address,words,reads,originalOwners⟩

def finish (src raw : ByteArray) (force : Bool) (plan : Plan) : Except String ByteArray := do
  let ⟨base,_,_,words,reads,originalOwners⟩ := plan
  let out ← DynamicRows.write src words reads
""" + tail + """

abbrev select := @withPlan Plan pure

theorem actual : withPlan (finish src raw force) src source raw force = moveRawPool src source raw force := rfl
end Patchelf.Elf.ClassView.MappedPathSet.PoolSource
""")
