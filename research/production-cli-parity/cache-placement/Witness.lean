import Patchelf.Elf.ProgramTablePlacement
import Patchelf.Elf.Parser
import Patchelf.Elf.Encoder
open Patchelf.Elf Patchelf.Elf.Encoder
def main : IO Unit := do
  let old ← IO.FS.readBinFile "../path-final"
  let staged ← IO.FS.readBinFile "staged"
  let e ← IO.ofExcept ((parse old).mapError reprStr)
  let s ← IO.ofExcept ((parse staged).mapError reprStr)
  let some p := ProgramTablePlacement.findPlacement e.elf (some 65536) s.elf
    | throw <| IO.userError "existing placement refused"
  let off := p.val.offset.val
  let end_ := off+p.val.phdrs.size*56
  unless (staged.extract off end_).data.all (· == 0) do throw <| IO.userError "occupied witness"
  let mut out := splice staged 32 (Writer.writeU64 off.toUInt64)
  for (row,i) in p.val.phdrs.zipIdx do
    out := splice out (off+i*56) (ProgramHeader.write row)
  IO.FS.writeBinFile "compact" out
  IO.println s!"selected offset={off} end={end_} count={p.val.phdrs.size} bytes={out.size}"
