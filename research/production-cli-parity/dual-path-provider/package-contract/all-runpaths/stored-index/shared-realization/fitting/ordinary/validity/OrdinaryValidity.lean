import OrdinaryFitFields
import ModeValidator

open Patchelf Patchelf.Elf Patchelf.CLI ClassView StoredNeeded
open CanonicalFitting OriginalComparison.ModeImage

namespace OrdinaryValidity
open OriginalComparison.ModeValidity

private theorem support (e : ElfFile) (valid : validateElfFile e = .ok ()) :
    validateElfFileWithSupport e (true,true) = .ok () := by
  unfold validateElfFile at valid
  cases a : decide e.sectionsNonOverlapping <;> cases b : decide e.shdrSectionDisjoint <;>
    simp only [a,b] at valid
  all_goals first | exact valid | exfalso; by_cases h : e.IsValid <;> simp [validateElfFileWithSupport,h] at valid

private theorem wire (r : Checked src ws h) (backed :
    ((rows src h).any (fun s => s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS &&
      s.size.val != 0 && src.size < s.offset.val+s.size.val)) = false)
    (separate : declaredSectionsDisjoint (rows src h)) (table : declaredTableDisjoint h (rows src h)) :
    validateBytes (emit src ws) = .ok () := by
  have header : r.pe.elf.header = h := by rw [r.modelEq]; rfl
  have sh := r.frames.tables.2.2
  unfold rows at sh backed separate table
  simpa only [validateBytes,r.result,validateImageSections,header,sh,emit_size,backed,
    Bool.false_eq_true,if_false,decide_eq_true separate,decide_eq_true table] using support r.pe.elf r.validation

/-- Eligibility only inspects the original typed ELF, its declared windows and compatible
    localized writes. The returned proof covers the actual normal fitting candidate. -/
def selected (s : Selection) (src text : ByteArray) : Except String
    (PLift (validateBytes (s.image {forceRpath := true} src text) = .ok ())) := do
  let ⟨bounds⟩ ← demand (s.lo ≤ s.hi ∧ s.poolAt+s.hi < src.size ∧ s.tagAt+8 ≤ src.size)
    "fitted slot or tag outside original"
  let ⟨tagFrame⟩ ← demand (Licensed src (PackageRpath.Fitting.tagPlan s) [OrdinaryRetained.slot s])
    "tag changes original slot"
  let ws := OrdinaryRetained.fields s src text
  let ⟨rights⟩ ← demand (Licensed src ws []) "inconsistent fitted writes"
  match head : Parse.parseHeader src with
  | .error _ => throw "original ELF64 header"
  | .ok h =>
    let e := original src h
    let some pi := e.dynstrIdx | throw "original named string table index"
    let some pool := e.dynstr | throw "original named string table"
    if wf : pool.WellFormed then
      let r ← validateOriginal src ws h rights head ⟨pool.bytes,wf⟩ pi s.lo s.hi
        (s.hi-s.lo+1) text true
      let sh := rows src h
      let ⟨backed⟩ ← demand (sh.any (fun k => k.type != Layout.ShType.SHT_NULL && k.type != Layout.ShType.SHT_NOBITS &&
        k.size.val != 0 && src.size < k.offset.val+k.size.val) = false) "original declared bytes absent"
      let ⟨separate⟩ ← demand (declaredSectionsDisjoint sh) "overlapping original sections"
      let ⟨table⟩ ← demand (declaredTableDisjoint h sh) "original section overlaps the section table"
      return ⟨OrdinaryRetained.same s src text bounds.1 bounds.2.1 bounds.2.2 tagFrame ▸ wire r backed separate table⟩
    else throw "original named string table termination"

#print axioms selected
end OrdinaryValidity
