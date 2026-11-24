private theorem pushMap (f : β → γ) (x : Except ε α) (k : α → Except ε β) :
    Except.map f (x >>= k) = (x >>= fun a => Except.map f (k a)) := by cases x <;> rfl

theorem sameQualify (src : ByteArray) (text : String) : qualify src text = originalQualify src text := by
  simp only [qualify,qualifiedAction,originalQualify,pushMap]
  rfl
end Fit
#print axioms Fit.sameQualify
