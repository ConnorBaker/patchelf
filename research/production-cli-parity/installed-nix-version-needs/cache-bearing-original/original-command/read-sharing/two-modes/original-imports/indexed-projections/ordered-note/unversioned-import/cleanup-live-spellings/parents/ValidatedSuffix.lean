import FullRetained
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace Patchelf.Elf.ResolutionCache.Phases
deriving instance DecidableEq for ElfIdent,ElfHeader

def validatedSuffix (src body : ByteArray) (ws : Words) (target : ParsedElf)
    (parsed : parse (emit body ws)=.ok target) (validated : validateElfFile target.elf = .ok ()) :
    Option (PLift (parse (emit src ws)=.ok target ∧ validateBytes (emit src ws)=.ok ())) := do
  let some ⟨h,hs⟩ := (projectedHeader body ws).attach | none
  let some ⟨g,hg⟩ := (projectedHeader src ws).attach | none
  if geo : body.size ≤ src.size ∧ body=src.extract 0 body.size ∧ 64≤body.size ∧ g=h ∧
      Licensed body ws [] ∧ h.phoff.val+h.phnum.toNat*56 ≤ body.size ∧
      h.shoff.val+h.shnum.toNat*64 ≤ body.size ∧ ∀ r ∈ sectionImage body ws h,
        r.type ≠ Layout.ShType.SHT_NOBITS → r.offset.val+r.size.val ≤ body.size then
    return ⟨by
      obtain ⟨bound,pre,enough,equal,small,pg,se,ranges⟩ := geo
      have fit : Fits ws body.size := fun w hw => ⟨(small.1 w hw).2.1 ▸ (small.1 w hw).1,(small.1 w hw).2.1⟩
      have same : emit body ws = (emit src ws).extract 0 body.size := by
        have cap := emit_prefix src ws body.size bound fit
        rw [← pre] at cap;exact cap
      have large : Licensed src ws [] := ⟨fun w hw => ⟨Nat.le_trans (small.1 w hw).1 bound,(small.1 w hw).2⟩,by simp⟩
      have big := projected_header large (Nat.le_trans enough bound) hg
      have old := projected_header small enough hs
      have fin := extend_image (emit body ws) (emit src ws) body.size h target same parsed old (equal ▸ big)
        (by simpa only [emit_size] using pg) (by simpa only [emit_size] using se)
        (by simpa only [sections small h se,emit_size] using ranges)
      exact ⟨fin,by simp [validateBytes,fin,validated]⟩⟩
  none
end Patchelf.Elf.ResolutionCache.Phases
