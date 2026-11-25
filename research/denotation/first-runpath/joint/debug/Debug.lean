import Editor.FirstRunpath

open Editor Editor.Dynamic

namespace JointDebug

/-- All DEBUG operand addresses in an already stopped ELF64 main-executable table.
    glibc selects the last one. The complete list also records earlier occurrences. -/
def slots (base : Nat) (rows : List WordRow) : List Nat :=
  ((rows.map (·.1 == 21)).zipIdx).filterMap fun (marked,i) =>
    if marked then some (base + 16*i + 8) else none

/-- The scalar assignment used by the ordinary candidate changes no DEBUG occurrence.
    At one base, the complete address list and therefore its last element are unchanged. -/
theorem slots_assignment (base strSize arrayVA arrayLen poolVA poolSize verVA : Nat) (rows : List WordRow) :
    slots base (rows.map fun row =>
      (FirstRunpath.assignment strSize arrayVA arrayLen poolVA poolSize verVA row.1).getD row) =
    slots base rows := by
  have keep (r : WordRow) :
      (((FirstRunpath.assignment strSize arrayVA arrayLen poolVA poolSize verVA r.1).getD r).1 == 21)
        = (r.1 == 21) := by
    unfold FirstRunpath.assignment
    split <;> simp_all
  simp only [slots, List.map_map, Function.comp_def, keep]

/-- Elect each file's active table again before asking glibc's last-DEBUG question. -/
def fileSlots (b : ByteArray) : Except String (List Nat) := do
  let (site,_) ← prefixSite b
  let f := Header.format b
  unless f.wide && !f.big && (← f.read b 16 2) == 2 && (← f.read b 18 2) == 183 do
    throw "expected little-endian ELF64 AArch64 executable"
  return slots site.entry.va (← wordsIn f (site.entry.file.bytes b))

example : slots 64 [(21,0),(13,0),(21,16),(0,0)] = [72,104] := rfl

end JointDebug

def main (args : List String) : IO Unit := do
  for file in args do
    let addrs ← IO.ofExcept (JointDebug.fileSlots (← IO.FS.readBinFile file))
    IO.println s!"{addrs} {addrs.getLast?.getD 0}"
