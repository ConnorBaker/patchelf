import ModeRelocs
open Patchelf Elf ClassView
namespace ModeRelocationControl
def trial (src : ByteArray) (tag : Nat) := do
  let s ← ModeWitness.acquire src "/nonexistent".toUTF8 tag
  let c ← ModeVirtual.capture s
  let r ← ModeRelocations.source s c
  return r.tables.map fun (p : RelocationTable × Bool) => (p.1.role,p.1.entrySize,p.1.records.size,p.2)
def run : IO Unit := do
  let paths ← IO.getEnv "MODE_RELOC_FILES"
  for name in paths.get!.splitOn ":" do
    let bytes ← IO.FS.readBinFile (System.FilePath.mk name)
    for tag in [15,29] do
      IO.println s!"{(System.FilePath.mk name).fileName} {tag} {repr (trial bytes tag)}"
end ModeRelocationControl
#eval ModeRelocationControl.run
