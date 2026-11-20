import WindowSchedule
import GrowRows
open Patchelf.Elf Patchelf.CLI Patchelf.Research.TablePlacement Patchelf.Elf.Encoder
namespace FixedOrigin.GrowingNames.Transport

def originalSchedule (h : GrowRows.Source src e text) (r : TableResources page e (h.edited false)) :
    Except String ((base : Nat) × (len : Nat) × Schedule r.placed base len h.v.dynstr.size) := do
  match orig : (GrowRows.selected src e h.v h.row text).map Prod.fst with
  | none => throw "no original growing slot"
  | some (lo,hi) =>
    let some base := addrTagTarget (PlacedDynamic.backing r) .strtab | throw "no planned string-table address"
    match pool : (h.edited false).dynstr with
    | none => throw "no edited string-table section"
    | some ds =>
      let ⟨raw,_,rows⟩ ← growthRows e h.v text lo hi
      have actualRows : (h.edited false).dynamic = some (raw.map (retagValue h.v.dynstr.size.toUInt64)) := by
        simpa only [GrowRows.Source.edited,orig] using rows
      let s ← scheduleRaw e (h.edited false) h.v.dynstr.size base r ds pool raw actualRows
      return ⟨base,ds.bytes.size,s⟩
end FixedOrigin.GrowingNames.Transport
#print axioms FixedOrigin.GrowingNames.Transport.originalSchedule
