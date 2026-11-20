import Init.Data.ByteArray.Lex
#synth LawfulBEq ByteArray
example (xs : Array (Nat × ByteArray)) : (xs == xs) = true := by simp
