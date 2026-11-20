import ModeImage
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace OriginalComparison.ModeImage

structure Checked (src : ByteArray) (ws : Words) (h : ElfHeader) where
  pe : ParsedElf
  result : parse (emit src ws) = .ok pe
  modelEq : pe.elf = model src ws h
  validation : validateElfFile pe.elf = .ok ()
  frames : Frames src ws h

def validateOriginal (src : ByteArray) (ws : Words) (h : ElfHeader)
    (lic : Licensed src ws []) (head : Parse.parseHeader src = .ok h) :
    Except String (Checked src ws h) := do
  if geom : Licensed src ws [⟨0,64⟩] ∧
      (∀ k : Fin h.phnum.toNat, Licensed src ws [pcell h k]) ∧
      (∀ k : Fin h.shnum.toNat, Licensed src ws [scell h k]) then
    let g : Frames src ws h := ⟨geom.1,geom.2.1,geom.2.2⟩
    let sourceRows := rows src h
    if cover : ∀ k : Fin sourceRows.size, sourceRows[k].type ≠ Layout.ShType.SHT_NOBITS →
        if ws.any (fun w => (field sourceRows[k]).overlaps w.1)
        then (field sourceRows[k]).pos+(field sourceRows[k]).len ≤ src.size
        else Licensed src ws [field sourceRows[k]] then
      have complete : Resource src ws h := by
        intro sh mem
        obtain ⟨k,hk,eq⟩ := Array.getElem_of_mem mem
        exact eq ▸ cover ⟨k,hk⟩
      let m := model src ws h
      if valid : m.IsValid then
        match checked : validateElfFile m with
        | .error e => throw e.message
        | .ok () =>
          let pe : ParsedElf := ⟨m,valid⟩
          have result : parse (emit src ws) = .ok pe := by
            unfold parse
            rw [image lic g complete head]
            change (if v : m.IsValid then _ else _) = _
            rw [dif_pos valid]
            rfl
          return ⟨pe,result,rfl,checked,g⟩
      else throw "predicted sections form an invalid ELF"
    else throw "one original section view cannot be transported"
  else throw "file header or program/section declarations changed"

end OriginalComparison.ModeImage
#print axioms OriginalComparison.ModeImage.validateOriginal
