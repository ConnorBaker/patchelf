import Assigned
import FirstNul
import VersionSlotFacts
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace DirectFitting
theorem selectedProduced (opts : Options) (src : ByteArray) (e : ElfFile) (tv : ValidElfFile)
    (path : ByteArray) (row : DynEntry) (slot : MappedPathSet.VersionSlot src)
    (pool : CLI.requirePathPool src e = .ok ())
    (occupied : (e.dynstr.any (·.bytes.isEmpty) ||
      (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) = false)
    (single : (e.dynamic.getD #[]).filter (·.isRpathish) = #[row])
    (changed : (e.dynstr.bind (·.lookup row.value.toNat)) != some path)
    (noDefs : e.sections.any (·.type == Elf.Layout.ShType.SHT_GNU_VERDEF) = false)
    (adapter : Adapter.ofElfFile e = .ok tv) (dynamic : tv.dynamic.isSome)
    (original : exclusiveSlotAt? src e tv row none (some path) = some (bounds,some slot))
    (fits : path.size ≤ slot.stop) (modes : slot.tags = [if opts.forceRpath then 15 else 29])
    (produced : MappedPathSet.versionSlot src area index old path = .ok slot) :
    let out := StoredNeeded.emit src [(slot.span,slot.bytes)]
    CLI.replacePathRowsBytes opts src e path = .ok (.bytes out) ∧
    (StringTable.mk (slot.span.bytes out)).lookup 0 =
      some ((StringTable.findNullFrom path 0 0).getD path) ∧
    ∀ r ∈ slot.reads, r.bytes out = r.bytes src := by
  obtain ⟨patch,bound,_⟩ := VersionNameUse.slot_patch src area index old path produced
  have got := rewrittenName (slot.span.bytes src) path _ slot.stop bound fits (wire path)
  rw [←patch] at got
  simpa only [wire] using selected opts src e tv path row slot pool occupied single changed noDefs
    adapter dynamic original fits modes (got.trans (wire path).symm)

#print axioms selectedProduced
end DirectFitting
