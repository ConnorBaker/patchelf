import FitFromOriginal
import SourcePlanImage
open OriginalComparison.ForceCLI

theorem SourcePlanImage.original (src text : ByteArray) (dest : String) :
    SourcePlanImage.qualify src text (singleOptions dest false) = CacheFitImage.qualify src text dest := rfl
#print axioms SourcePlanImage.original
