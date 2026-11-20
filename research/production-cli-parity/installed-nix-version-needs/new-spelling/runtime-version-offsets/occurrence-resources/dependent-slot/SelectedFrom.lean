import Assigned
import FirstNul
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace DirectFitting
theorem fromSelection {src path : ByteArray} {slot : MappedPathSet.VersionSlot src}
    {defs : Option (SourceDefinitions src)}
    (chosen : exclusiveSlotAt? src e tv row defs (some path) = some (bounds,some slot)) :
    ∃ area index old, MappedPathSet.SlotFrom area index old path slot := by
  unfold exclusiveSlotAt? at chosen
  cases h : exclusiveSlotFrom? src e tv row defs (some path) with
  | none => simp [h] at chosen
  | some pair =>
    obtain ⟨b, o⟩ := pair
    cases o with
    | none => simp [h] at chosen
    | some z =>
      simp [h] at chosen
      exact chosen.2 ▸ z.property

theorem selectedFrom (opts : Options) (src : ByteArray) (e : ElfFile) (tv : ValidElfFile)
    (path : ByteArray) (row : DynEntry) (slot : MappedPathSet.VersionSlot src)
    (pool : CLI.requirePathPool src e = .ok ())
    (occupied : (e.dynstr.any (·.bytes.isEmpty) ||
      (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) = false)
    (single : (e.dynamic.getD #[]).filter (·.isRpathish) = #[row])
    (changed : (e.dynstr.bind (·.lookup row.value.toNat)) != some path)
    (noDefs : e.sections.any (·.type == Elf.Layout.ShType.SHT_GNU_VERDEF) = false)
    (adapter : Adapter.ofElfFile e = .ok tv) (dynamic : tv.dynamic.isSome)
    (original : exclusiveSlotAt? src e tv row none (some path) = some (bounds,some slot))
    (fits : path.size ≤ slot.stop) (modes : slot.tags = [if opts.forceRpath then 15 else 29]) :
    let out := StoredNeeded.emit src [(slot.span,slot.bytes)]
    CLI.replacePathRowsBytes opts src e path = .ok (.bytes out) ∧
    (StringTable.mk (slot.span.bytes out)).lookup 0 =
      some ((StringTable.findNullFrom path 0 0).getD path) ∧
    ∀ r ∈ slot.reads, r.bytes out = r.bytes src := by
  obtain ⟨area,index,old,origin⟩ := fromSelection original
  have authority := (slot.licensed.1 (slot.span,slot.bytes) (by simp)).1
  have bound : slot.stop < (slot.span.bytes src).size := by
    have limit := origin.cap.1
    dsimp at authority
    rw [origin.shape] at authority ⊢
    simp only [Span.bytes,ByteArray.size_extract]
    dsimp at authority
    omega
  have patch := origin.patch
  have got := rewrittenName (slot.span.bytes src) path _ slot.stop bound fits (wire path)
  rw [←patch] at got
  simpa only [wire] using selected opts src e tv path row slot pool occupied single changed noDefs
    adapter dynamic original fits modes (got.trans (wire path).symm)

#print axioms selectedFrom
end DirectFitting
