import CacheHeader
import OwnedDispatch
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
open OriginalComparison.ModeImage

def typedRead (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (enough : 64 ≤ src.size) :
    Option {pe : ParsedElf // parse (emit src ws) = .ok pe} := do
  let some ⟨h,rel⟩ := (projectedHeader src ws).attach | none
  if dims : h.phoff.val+h.phnum.toNat*56 ≤ src.size ∧ h.shoff.val+h.shnum.toNat*64 ≤ src.size then
    if frames : ∀ sh ∈ sectionImage src ws h, sh.type ≠ Layout.ShType.SHT_NOBITS →
        if ws.any (fun w => (field sh).overlaps w.1)
        then sh.offset.val+sh.size.val ≤ src.size else Licensed src ws [field sh] then
      let e := typedModel src ws h
      if hv : e.IsValid then
        have image := parse_image valid (projected_header valid enough rel) dims.1 dims.2 frames
        return ⟨⟨e,hv⟩,by simp [parse,image,bind,Except.bind,show (typedModel src ws h).IsValid from hv,pure,Except.pure,e]⟩
  none

end Patchelf.Elf.ResolutionCache.Phases
