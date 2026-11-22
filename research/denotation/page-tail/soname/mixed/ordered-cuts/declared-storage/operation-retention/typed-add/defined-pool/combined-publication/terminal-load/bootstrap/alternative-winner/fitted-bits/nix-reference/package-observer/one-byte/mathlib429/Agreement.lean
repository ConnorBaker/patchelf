import DirectMathlib
import Infix

theorem sameDirect (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :
    DirectMathlib.pick file key i old mask = FileByte.direct file.data key.data i old mask := by
  unfold DirectMathlib.pick FileByte.direct FileByte.bytes
  congr 1
  funext b
  congr 2
  exact Bool.eq_iff_iff.mpr <| by simpa using (FileByte.infix_iff (file.data.set i b) key.data).symm
#print axioms sameDirect
