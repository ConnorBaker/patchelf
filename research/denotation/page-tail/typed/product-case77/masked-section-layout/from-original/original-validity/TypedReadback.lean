import FamilyInput
import Image
open Patchelf Elf ClassView I386Image MappedPathSet.PoolSource
namespace TypedPlaced

/-- The wire result may scrub any pool bytes if every retained index remains in
    range and the ABI boundary bytes survive. Other typed section inputs agree. -/
def readback (t : ElfFile) (valid : t.IsValid) (e : ElfFile) : E (PLift e.IsValid) := do
  match pick : t.dynstrIdx with
  | none => throw "no typed pool"
  | some i =>
    if hi : i<t.sections.size then
      match old : t.sections[i].content with
      | .strtab st =>
        let pool := e.dynstr.getD ⟨{}⟩
        let a := t.updateSectionContent i (.strtab pool)
        let ⟨p⟩ ← demand (i≠t.header.shstrndx.toNat ∧ st.bytes.size≤pool.bytes.size ∧ pool.AbiWellFormed)
          "pool boundary or references"
        let ⟨shape⟩ ← demand (e.header.shstrndx=a.header.shstrndx ∧ e.sections.map rowRead=a.sections.map rowRead ∧ e.headerCountsConsistent)
          "encoded typed section readback"
        have reads : a.SameSectionReads e := {
          count := by simpa only [Array.size_map] using congrArg Array.size shape.2.1
          nameTable := shape.1
          row := by
            intro j hj ha
            have x := congrArg (fun xs : Array _ => xs[j]?) shape.2.1
            simpa only [Array.getElem?_map,Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem ha,Option.map_some,Option.some.injEq] using x }
        return ⟨reads.valid (pool_valid t i st pool valid hi old pick p.1 p.2.1 p.2.2) shape.2.2⟩
      | _ => throw "placed pool row"
    else throw "pool section extent"
end TypedPlaced
#print axioms TypedPlaced.readback
