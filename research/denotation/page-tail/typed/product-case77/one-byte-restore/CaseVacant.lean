import Patchelf.Elf.FileTrailer
open Patchelf.Elf.FileTrailer
namespace CaseRestore
theorem vacant {b : ByteArray} {r : Interval} (single : r.stop=r.start+1)
    (byte : b[r.start]?=some 0) : hasData b r=false := by
  unfold hasData
  rw [single]
  simp [getElem!_def,byte,pure,Id.run,bind]
end CaseRestore
