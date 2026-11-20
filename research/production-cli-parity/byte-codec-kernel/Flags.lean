import Std.Tactic.BVDecide

example (w : BitVec 8) : w ^^^ w = 0 := by bv_decide +kernel
example (w : BitVec 8) : w ^^^ w = 0 := by bv_decide +useKernel
example : (1 : BitVec 8) = 1 := by decide +kernel
