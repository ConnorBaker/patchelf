import Patchelf.Elf.ClassPlacement
open Patchelf Elf ClassView
namespace Patchelf.Research.FieldFusion
def originalTransport (v : View) (source out : ByteArray) (moves : Array Move) :
    Except String ByteArray := do
  let mut target := out
  let f := v.format
  for s in v.sections do
    if s.kind == 2 || s.kind == 11 then
      let schema := f.symbol
      need (s.file.len % schema.size == 0) "partial symbol table"
      for i in [:s.file.len/schema.size] do
        let base := s.file.pos+i*schema.size
        let sym := f.field source schema base
        if let some m := moves.find? (fun m => m.index == sym .link) then
          need (sym .value == m.old.addr && sym .fileSize == 0 &&
            sym .info % 16 == 3) "unhandled symbolic reference to moved storage"
          target ← f.put target schema base .value m.addr
  return target

theorem original_transport_eq (v : View) (source target : ByteArray) (moves : Array Move) :
    originalTransport v source target moves = transportOwners v source target moves := by
  unfold originalTransport transportOwners foldOwners
  rfl
end Patchelf.Research.FieldFusion
