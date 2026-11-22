import Accepted
open Patchelf Elf ClassView MappedPathSet
theorem unchangedProjection (r : ByteArray) (m : PathNameMeaning) :
    StoredDispatch.storedResult r m = setMeaning m r false := rfl
#print axioms unchangedProjection
