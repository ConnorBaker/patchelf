import Patchelf.CLI.Flags
import Patchelf.Elf.MappedRequirements
open Patchelf.Elf Patchelf.Elf.ClassView

def observed (src : ByteArray) := do
  let v ← view src
  let some layers := v.i386Pages src | throw "missing i386 pages"
  let dyn ← v.section src ".dynamic"
  let some linkedPool := v.sections[dyn.link]? | throw "missing linked pool"
  let linked ← pathRoleStrings (linkedPool.file.bytes src) (← v.format.rows src dyn.file)
  let syms ← v.section src ".dynsym"
  let some symsPool := v.sections[syms.link]? | throw "missing linked symbol strings"
  let linkedSymbols ← StoredRunpath.names v.format (syms.file.bytes src) (symsPool.file.bytes src)
  let worlds ← (← v.i386ProgramRoles src layers).mapM fun origin => do
    let (rows,_,pool) ← v.mappedStringTable src layers origin
    let names ← pathRoleStrings pool rows
    let addr ← dynamicValue rows 6 "duplicate SYMTAB" "missing SYMTAB"
    if syms.addr != addr then throw "fixture symbol extent mismatch"
    let symbols ← StoredRunpath.names v.format (← v.runtimeBytes (some layers) src addr syms.file.len) pool
    let needs ← MappedRequirements.demandRows v src layers rows pool
    return (names,symbols,needs.map fun (e : MappedRequirements.DemandEntry) =>
      (e.provider,e.occurrences.2.map fun (x : Nat × StoredNeeded.Auxiliary) => x.2.2.2.2.1))
  return (linked,linkedSymbols,worlds)

def main (files : List String) : IO Unit := do
  let [kind,oldFile,newFile] := files | throw <| IO.userError "expected case and two files"
  let (linked,linkedSymbols,old) ← IO.ofExcept <| observed (← IO.FS.readBinFile oldFile)
  let (fresh,freshSymbols,new) ← IO.ofExcept <| observed (← IO.FS.readBinFile newFile)
  let symbolCase := kind == "weak" || kind == "indexed"
  let elf := ByteArray.mk #[69,76,70,1,1,1]
  unless linked == fresh && linkedSymbols == freshSymbols && old.length == 2 && new.length == 2 do
    throw <| IO.userError "linked or mapped geometry differs"
  for ((rows,symbols,needs),(other,names,demands)) in old.zip new do
    unless rows == other && (symbols == names) == (!symbolCase) &&
        (needs == demands) == (kind != "aux" && kind != "file") do
      throw <| IO.userError "unexpected name change"
    if symbolCase then
      unless symbols[2]? == some (some elf) && names[2]? == some (some (elf.push 3)) do
        throw <| IO.userError "wrong mapped symbol"
    if kind == "aux" then
      unless needs[0]?.map (·.2) == some [elf] && demands[0]?.map (·.2) == some [elf.push 3] do
        throw <| IO.userError "wrong required version"
    if kind == "file" then
      unless needs[0]?.map (·.1) == some elf && demands[0]?.map (·.1) == some (elf.push 3) do
        throw <| IO.userError "wrong required provider"
  IO.println s!"{kind} linked and both mapped observations checked"
