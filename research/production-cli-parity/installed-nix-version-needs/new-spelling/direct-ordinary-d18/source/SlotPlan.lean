import Assigned
import FirstNul
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace DirectFitting

namespace SlotChecks
deriving instance DecidableEq for DynEntry
end SlotChecks
structure SlotPlan (opts : Options) (src path : ByteArray) (e : ElfFile) where
  tv : ValidElfFile
  row : DynEntry
  slot : MappedPathSet.VersionSlot src
  bounds : Nat × Nat
  area : Span
  pool : requirePathPool src e = .ok ()
  occupied : (e.dynstr.any (·.bytes.isEmpty) ||
    (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) = false
  single : (e.dynamic.getD #[]).filter (·.isRpathish) = #[row]
  changed : (e.dynstr.bind (·.lookup row.value.toNat)) != some path
  noDefs : e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false
  adapter : Adapter.ofElfFile e = .ok tv
  dynamic : tv.dynamic.isSome
  original : exclusiveSlotAt? src e tv row none (some path) = some (bounds,some slot)
  fits : path.size ≤ slot.stop
  modes : slot.tags = [if opts.forceRpath then 15 else 29]
  patch : slot.bytes = rewritePathRange (slot.span.bytes src) 0 slot.stop path
  bound : slot.stop < (slot.span.bytes src).size

def readSlotPlan (opts : Options) (src path : ByteArray) (e : ElfFile) : Option (SlotPlan opts src path e) := do
  match hAdapter : Adapter.ofElfFile e with
  | .error _ => none
  | .ok tv => do
    let rows := (e.dynamic.getD #[]).filter (·.isRpathish)
    let row ← rows[0]?
    match hOriginal : exclusiveSlotAt? src e tv row none (some path) with
    | some (bounds,some slot) => do
      let pool ← e.dynstrIdx.bind (e.sections[·]?)
      let area := Span.mk pool.offset.val pool.encodedSize
      match hp : requirePathPool src e with
      | .error _ => none
      | .ok () => do
        if h :
            (e.dynstr.any (·.bytes.isEmpty) || (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) = false ∧
            rows = #[row] ∧ ((e.dynstr.bind (·.lookup row.value.toNat)) != some path) ∧
            e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false ∧ tv.dynamic.isSome ∧
            path.size ≤ slot.stop ∧ slot.tags = [if opts.forceRpath then 15 else 29] ∧
              slot.bytes = rewritePathRange (slot.span.bytes src) 0 slot.stop path ∧
              slot.stop < (slot.span.bytes src).size then
          let ⟨ho,hs,hc,hn,hd,hf,hm,patch,bound⟩ := h
          return ⟨tv,row,slot,bounds,area,hp,ho,hs,hc,hn,hAdapter,hd,hOriginal,hf,hm,patch,bound⟩
        else none
    | _ => none

theorem SlotPlan.result (q : SlotPlan opts src path e) :
    let out := StoredNeeded.emit src [(q.slot.span,q.slot.bytes)]
    replacePathRowsBytes opts src e path = .ok (.bytes out) ∧
    (StringTable.mk (q.slot.span.bytes out)).lookup 0 =
      some ((StringTable.findNullFrom path 0 0).getD path) ∧
    ∀ r ∈ q.slot.reads, r.bytes out = r.bytes src := by
  have spelling := rewrittenName (q.slot.span.bytes src) path _ q.slot.stop q.bound q.fits (wire path)
  rw [←q.patch] at spelling
  simpa only [wire] using selected opts src e q.tv path q.row q.slot q.pool q.occupied q.single q.changed
    q.noDefs q.adapter q.dynamic q.original q.fits q.modes (spelling.trans (wire path).symm)
end DirectFitting
