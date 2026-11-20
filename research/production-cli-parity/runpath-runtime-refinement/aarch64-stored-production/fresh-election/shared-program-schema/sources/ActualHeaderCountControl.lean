import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView
 def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "ACTUAL_PUBLIC_OUTPUT MUTANT")
  let good ← IO.FS.readBinFile input
  let v ← IO.ofExcept (view good)
  let bad ← IO.ofExcept (v.format.put good v.format.header 0 .phnum 0)
  unless v.pht.bytes good == v.pht.bytes bad do throw (IO.userError "changed PHT")
  let b ← IO.ofExcept (view bad)
  IO.FS.writeBinFile output bad
  IO.println s!"good.actualSegments={v.segments.size} bad.actualSegments={b.segments.size} samePhysicalPHT=true"
  for (label,bytes) in [("normal",good),("count0",bad)] do
    match StoredRunpath.read bytes with
    | .ok (r,_) => IO.println s!"{label}.freshRead.ok names={r.names.size} rows={r.rows.length}"
    | .error e => IO.println s!"{label}.freshRead.error={e}"
