import Layout
import Lean
open Patchelf.Elf.Layout

theorem pageStarts (n : Nat) (aligned : n % 65536 = 0) : roundUp n 65536 = n := by
  unfold roundUp
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  lia
