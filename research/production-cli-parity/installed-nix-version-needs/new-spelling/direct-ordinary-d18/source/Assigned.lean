import Patchelf.CLI
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView
namespace DirectFitting

theorem assigned (slot : MappedPathSet.VersionSlot src) (tv : ValidElfFile)
    (fits : path.size ≤ slot.stop) (mode : slot.tags = [if force then 15 else 29]) :
    CLI.realizePathSlot src tv force path (some (bounds,some slot)) =
      .inl (StoredNeeded.emit src [(slot.span,slot.bytes)]) ∧
    DynamicRows.write src [(slot.span,slot.bytes)] slot.reads =
      .ok (StoredNeeded.emit src [(slot.span,slot.bytes)]) ∧
    slot.span.bytes (StoredNeeded.emit src [(slot.span,slot.bytes)]) = slot.bytes ∧
    ∀ read ∈ slot.reads, read.bytes (StoredNeeded.emit src [(slot.span,slot.bytes)]) = read.bytes src := by
  exact ⟨by simp [CLI.realizePathSlot,fits,mode], DynamicRows.write_useful slot.licensed,
    DynamicRows.written slot.licensed (by simp),
    fun _ member => DynamicRows.preserved slot.licensed member⟩

theorem reached (opts : CLI.Options) (src : ByteArray) (e : ElfFile) (tv : ValidElfFile)
    (source : Adapter.ofElfFile e = .ok tv) (dyn : tv.dynamic.isSome)
    (slot : MappedPathSet.VersionSlot src) (fits : path.size ≤ slot.stop)
    (mode : slot.tags = [if opts.forceRpath then 15 else 29])
    (choose : (v : ValidElfFile) → v.dynamic.isSome → ByteArray ⊕ ValidElfFile)
    (atSource : choose tv dyn = CLI.realizePathSlot src tv opts.forceRpath path (some (bounds,some slot))) :
    CLI.runDynChoice opts opName e choose (some src) =
      .ok (.bytes (StoredNeeded.emit src [(slot.span,slot.bytes)])) := by
  unfold CLI.runDynChoice
  simp only [source]
  split
  · next h => simp [h] at dyn
  · rw [atSource, (assigned slot tv fits mode).1]

#print axioms assigned
#print axioms reached
end DirectFitting

namespace DirectFitting
open Patchelf.CLI
theorem selected (opts : Options) (src : ByteArray) (e : ElfFile) (tv : ValidElfFile)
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
    (spelling : (StringTable.mk slot.bytes).lookup 0 = (StringTable.mk (path.push 0)).lookup 0) :
    let out := StoredNeeded.emit src [(slot.span,slot.bytes)]
    CLI.replacePathRowsBytes opts src e path = .ok (.bytes out) ∧
    (StringTable.mk (slot.span.bytes out)).lookup 0 = (StringTable.mk (path.push 0)).lookup 0 ∧
    ∀ r ∈ slot.reads, r.bytes out = r.bytes src := by
  refine ⟨?_, ?_, fun _ member => DynamicRows.preserved slot.licensed member⟩
  rotate_left
  · rw [DynamicRows.written slot.licensed (by simp : (slot.span,slot.bytes) ∈ [(slot.span,slot.bytes)])]
    exact spelling
  unfold CLI.replacePathRowsBytes
  simp only [occupied,Bool.false_eq_true,↓reduceIte,pool,bind,pure,Except.bind,Except.pure,single]
  have unequal : ((e.dynstr.bind (·.lookup row.value.toNat)) == some path) = false := by
    simpa only [bne, Bool.not_eq_true'] using changed
  simp [unequal,CLI.withVersionPath,noDefs,CLI.runDynChoice,adapter,original,CLI.realizePathSlot,fits,modes]
  split <;> rename_i heq <;> split at heq <;> simp_all
#print axioms selected
end DirectFitting
