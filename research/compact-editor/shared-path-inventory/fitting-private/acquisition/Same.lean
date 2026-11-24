import Shape
import DirectFrame
open Editor Header
open private namedQ fields from Shape
open private namedAreas fieldAreas from DirectFrame
example (src : ByteArray) (t : Section.Table) (name : ByteArray) :
    (namedQ name t).spans src = namedAreas src t := by
  simp only [namedQ,namedAreas,Acquisition.Query.spans,Area.bytes,Area.stop,Nat.zero_add]
  split <;> rename_i h <;> simp [h,Acquisition.Query.spans,Except.toOption]
example (src : ByteArray) (dyn st : Entry) :
    (fields dyn st).spans src = fieldAreas dyn st := rfl
#print axioms Acquisition.fittingRead
#print axioms DirectAcquisition.fittingRead
