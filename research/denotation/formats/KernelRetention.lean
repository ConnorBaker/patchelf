import Editor.InterpreterField

namespace Editor.Interpreter

theorem kernelReading_iff (field name : ByteArray) : kernelReading field = .ok name ↔
    (2 ≤ field.size ∧ field.size ≤ 4096 ∧ field.data.back? = some 0) ∧
    0 ∉ name.data ∧ field.extract 0 (name.size+1) = name.push 0 := by
  by_cases valid : 2 ≤ field.size ∧ field.size ≤ 4096 ∧ field.data.back? = some 0
  · simpa [kernelReading,valid.1,valid.2.1,valid.2.2] using
      (StringPool.lookup_iff_wire (src:=field) (name:=name) (i:=0))
  · have bad : ¬((2 ≤ field.size ∧ field.size ≤ 4096) ∧ field.data.back? = some 0) := by
      simpa only [and_assoc] using valid
    simp [kernelReading,Bool.and_eq_true,bad,valid,bind,Except.bind,throw]

theorem kernelReading_kept (original : kernelReading before = .ok name)
    (size : after.size = before.size) (last : after.data.back? = before.data.back?)
    (prefixRead : after.extract 0 (name.size+1) = before.extract 0 (name.size+1)) :
    kernelReading after = .ok name := by
  rw [kernelReading_iff,size,last,prefixRead]
  exact (kernelReading_iff ..).mp original

end Editor.Interpreter
