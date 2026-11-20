import ImageFrame
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded DirectParser
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "original CLI")
  let src ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let some pool := e.dynstrIdx | throw (IO.userError "no dynstr")
  let some s := e.sections.find? (fun s => s.type == Layout.ShType.SHT_PROGBITS &&
    s.flags.toNat % 8 ≥ 4 && s.encodedSize > 0) | throw (IO.userError "no executable section")
  for (label,pos) in [("LOAD marker",852),("ELF header",0),("executable section",s.offset.val)] do
    let some x := src[pos]? | throw (IO.userError "invalid source probe")
    let same : Words := [(⟨pos,1⟩,⟨#[x]⟩)]
    let different : Words := [(⟨pos,1⟩,⟨#[x ^^^ 1]⟩)]
    let admitted := (frames? src same e.header pool).isSome
    let alt := (frames? src different e.header pool).isSome
    IO.println s!"{label} offset={pos} equal={admitted} changed={alt}"
    unless admitted && alt == (label == "LOAD marker") do throw (IO.userError "unexpected source licence")
