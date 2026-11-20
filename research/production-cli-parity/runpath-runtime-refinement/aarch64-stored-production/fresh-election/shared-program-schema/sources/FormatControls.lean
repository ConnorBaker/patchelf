import SharedSchemaLaw
open Patchelf.Elf.ClassView
 def main : IO Unit := do
  let mut count := 0
  for wide in [false,true] do
    for msb in [false,true] do
      let f : Format := ⟨wide,msb⟩
      for seed in [0,1,2^80+2^32+0x12345678] do
        let bytes := f.encodeProgramSchema (fun _ => seed) f.program
        unless bytes.size == f.program.size do throw (IO.userError "row size")
        for slot in (f.program.map Prod.fst ++ [Slot.ident]) do
          unless f.field bytes f.program 0 slot == seed % 256^(f.program.locate slot 0).len do
            throw (IO.userError "field right inverse")
          count := count+1
        IO.println s!"wide={wide} msb={msb} seed={seed} size={bytes.size} first={bytes[0]?.map UInt8.toNat}"
  IO.println s!"field checks={count}"
