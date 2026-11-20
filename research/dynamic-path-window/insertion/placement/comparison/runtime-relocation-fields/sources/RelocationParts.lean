import SharedDefinitionEquiv
import Field
import ScalarDescription
namespace ElfDenotation.Replacement.SymbolRelocations
open SharedDefinitionProbe ScalarDescriptionProbe
/-- Exact relocationParts extraction from SymbolRelocations; no codec change. -/
def relocationParts : UInt64 ≃ UInt32 × UInt32 :=
  uint64Fin.trans <|
    (finCongr (by decide)).trans <|
    finProdFinEquiv.symm.trans (Equiv.prodCongr uint32Fin.symm uint32Fin.symm)
end ElfDenotation.Replacement.SymbolRelocations
