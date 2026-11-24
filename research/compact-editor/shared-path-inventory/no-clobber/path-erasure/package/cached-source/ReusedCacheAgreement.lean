import ReusedPriorConstruction
import ReusedCacheConstruction
open Editor Header ResolutionNote
namespace Compare
theorem rendering (f src st ss ph names edge index pos va size) :
    PriorConstruction.metadata f src st ss ph edge index pos va size =
      directoryWrites src f st ss names ph edge pos va 0 size size true index := by
  simp [PriorConstruction.metadata,directoryWrites]
theorem post_eq (src desc first ws rs ph bytes) :
    PriorConstruction.post src desc first ws rs ph bytes = ReusedCache.post src desc first ws rs ph bytes := rfl
theorem admission (src desc : ByteArray) (place : ReusedCache.Placement src desc) :
    PriorConstruction.buildWith src desc place = ReusedCache.buildWith src desc place := by
  unfold PriorConstruction.buildWith ReusedCache.buildWith
  simp only [←rendering, PriorConstruction.spans,ReusedCache.spans,post_eq]
  rfl
end Compare
#print axioms Compare.admission
