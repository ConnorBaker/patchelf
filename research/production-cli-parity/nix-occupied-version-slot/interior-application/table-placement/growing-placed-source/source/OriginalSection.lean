import AdapterContent
import GrowRows
open Patchelf.Elf Patchelf.CLI
namespace FixedOrigin.AdapterContent
def CoreContent (h : GrowRows.Source src e text) (i : Nat) : Except String (PLift
    ((h.edited false).contentAt (some i) =
      (if e.dynstrIdx = some i then some (.strtab ⟨
        (replacePathAt h.v false text ((GrowRows.selected src e h.v h.row text).map Prod.fst)).dynstr.bytes⟩)
       else e.contentAt (some i)))) :=
  content e _ i
end FixedOrigin.AdapterContent
#print axioms FixedOrigin.AdapterContent.CoreContent
