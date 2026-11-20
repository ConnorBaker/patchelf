import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView

def agreement (bs : ByteArray) := do
  let v ← view bs
  let sec ← v.section bs ".dynamic"
  let some pool := v.sections[sec.link]? | throw "missing numeric pool"
  let linked ← refStrings (pool.file.bytes bs) (← v.format.rows bs sec.file)
  let mapped ← runtimeStrings v bs
  let (reg,syms) ← StoredRunpath.observe bs
  return s!"refs={reg.size} names={syms.size} linked==registered={linked == reg} runtime==registered={mapped == reg}"

def firstRequirement (bs : ByteArray) (runtime : Bool) := do
  let v ← view bs
  let role ← v.directStringRole bs "runtime origin" "runtime coordinate" "missing tag"
  let addr ← StoredRunpath.uniqueValue role.rows.toList 0x6ffffffe
  let i ← uniqueIndex v.sections (fun s => s.kind == 0x6ffffffe && s.addr == addr) "VERNEED"
  let some sec := v.sections[i]? | throw "missing version section"
  let some p := v.sections[sec.link]? | throw "missing linked string table"
  let area ← v.backing bs addr sec.file.len
  let pool := StringTable.mk ((if runtime then role.pool else p.file).bytes bs)
  let ((_,aux),_) ← (StoredNeeded.requirement v.format area ⟨true,⟨area.pos+4,4⟩,pool,pool⟩).run bs
  return s!"firstRequirementAux={aux.length}"

def main (args : List String) : IO Unit := do
  let showResult := fun (r : Except String String) => match r with
    | .error e => "error " ++ e | .ok s => s
  for file in args do
    let bs ← IO.FS.readBinFile file
    IO.println (String.intercalate "\t" [file,showResult (agreement bs),
      showResult (firstRequirement bs false),showResult (firstRequirement bs true)])
