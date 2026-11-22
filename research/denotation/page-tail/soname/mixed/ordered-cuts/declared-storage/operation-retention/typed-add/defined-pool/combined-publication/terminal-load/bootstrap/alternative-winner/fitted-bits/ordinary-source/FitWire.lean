import Acquire
import ModeValidator
open Patchelf Elf ClassView StoredNeeded CLI
namespace LicensedFitting
open OriginalComparison.ModeImage
private theorem layout (e : ElfFile) (v : e.IsValid) (ok : validateElfFile e = .ok ()) :
    validateLayoutWithSupport e v (true,true) false = .ok () := by
  unfold validateElfFile validateElfFileWithSupport at ok
  simp only [dif_pos v] at ok
  cases hs : decide e.sectionsNonOverlapping <;> cases hd : decide e.shdrSectionDisjoint <;>
    simp_all [validateLayoutWithSupport]

def wire {force : Bool} (r : Fitted src raw extra (if force then 15 else 29)) : Except String (PLift (validateBytes (emit src r.words) = .ok ())) := do
  let ⟨rights⟩ ← require' (Licensed src r.words []) "inconsistent fitted words"
  match head : Parse.parseHeader src with
  | .error _ => throw "original ELF64 header"
  | .ok h =>
    let e := OriginalComparison.ModeImage.original src h
    let some pi := e.dynstrIdx | throw "missing original dynstr"
    let some p := e.sections[pi]? | throw "missing original pool owner"
    let some pool := e.dynstr | throw "missing original pool"
    if wf : pool.WellFormed then
      let lo := r.slot.span.pos - p.offset.val
      let checked ← validateOriginal src r.words h rights head ⟨pool.bytes,wf⟩ pi lo (lo+r.slot.stop)
        r.slot.span.len raw force
      let sh := rows src h
      let ⟨backed⟩ ← require' (sh.any (fun k => k.type != Layout.ShType.SHT_NULL && k.type != Layout.ShType.SHT_NOBITS &&
        k.size.val != 0 && src.size < k.offset.val+k.size.val) = false) "missing original section payload"
      let ⟨sects⟩ ← require' (declaredSectionsDisjoint sh) "overlapping original sections"
      let ⟨table⟩ ← require' (declaredTableDisjoint h sh) "original section overlaps directory"
      return ⟨by
        dsimp only [sh] at backed sects table
        have he : checked.pe.elf.header = h := by rw [checked.modelEq]; rfl
        have hs := checked.frames.tables.2.2
        change Decode.decodeShdrs _ _ _ = _ at hs
        simpa only [validateBytes,checked.result,declaredSectionSupport,he,hs,emit_size,backed,
          Bool.false_eq_true,if_false,decide_eq_true sects,decide_eq_true table,pure,Except.pure,
          bind,Except.bind] using layout checked.pe.elf checked.pe.isValid checked.validation⟩
    else throw "original named pool termination"
end LicensedFitting
#print axioms LicensedFitting.wire
