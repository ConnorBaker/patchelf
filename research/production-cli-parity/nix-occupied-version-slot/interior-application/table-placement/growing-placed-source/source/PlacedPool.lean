import OriginalSection
import PlacedPayload
open Patchelf.Elf Patchelf.CLI Patchelf.Research.TablePlacement
open FixedOrigin.Relocations.Independent
namespace FixedOrigin.AdapterContent

def pool (h : GrowRows.Source src e path) (r : TableResources page e (h.edited false)) :
    Except String {i : Nat // e.dynstrIdx = some i ∧ r.placed.contentAt (some i) =
      some (.strtab ⟨(replacePathAt h.v false path ((GrowRows.selected src e h.v h.row path).map Prod.fst)).dynstr.bytes⟩)} := do
  match ix : e.dynstrIdx with
  | none => throw "missing original string pool"
  | some i =>
    let ⟨copy⟩ ← CoreContent h i
    if hi : i < (h.edited false).sections.size then
      if ho : i < r.placed.sections.size then
        let typed := replacePathAt h.v false path ((GrowRows.selected src e h.v h.row path).map Prod.fst)
        have sc : ((h.edited false).sections[i]'hi).content = .strtab ⟨typed.dynstr.bytes⟩ := by
          simpa [ix,ElfFile.contentAt,hi,typed] using copy
        have stable : Stable ((h.edited false).sections[i]'hi).content := by rw [sc]; trivial
        have keep := placed_content r i hi ho stable
        return ⟨i,rfl,by simpa [ElfFile.contentAt,ho,typed] using congrArg some (keep.trans sc)⟩
      else throw "source pool outside placed section table"
    else throw "source pool outside edited section table"
end FixedOrigin.AdapterContent
#print axioms FixedOrigin.AdapterContent.pool
