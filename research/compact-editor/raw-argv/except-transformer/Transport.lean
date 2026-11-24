import OneInput

namespace CommandLaw

def layered (x : EIO (Sum IO.Error ByteArray) α) : ExceptT ByteArray IO α := ExceptT.mk fun w =>
  match x w with
  | .error (.inl e) t => .error e t
  | .error (.inr b) t => .ok (.error b) t
  | .ok a t => .ok (.ok a) t

theorem joined_layered (x : EIO (Sum IO.Error ByteArray) α) : joined (layered x) = x := by
  funext w
  simp only [joined,layered,ExceptT.run,ExceptT.mk]
  cases x w with
  | ok => rfl
  | error e t => cases e <;> rfl

theorem layered_joined (x : ExceptT ByteArray IO α) : layered (joined x) = x := by
  apply ExceptT.ext
  funext w
  simp only [joined,layered,ExceptT.run,ExceptT.mk]
  cases x w with
  | error => rfl
  | ok a t => cases a <;> rfl

end CommandLaw
