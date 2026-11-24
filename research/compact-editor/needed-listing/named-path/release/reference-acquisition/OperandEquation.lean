import Roster
open Editor Editor.Dynamic
open private Image Image.operands Image.references Image.pool from Editor.Dynamic
open private refsIn from Roster

/-- Resolver acquisition from a successful numeric pass has exactly the original result,
including the first error. No hypotheses about a particular input or request are needed. -/
theorem operandEquation (v : Image) (src : ByteArray) :
    (do let a ← Image.operands v src; let b ← Image.references v src; return (a,b)) =
    (do let a ← Image.operands v src; let b ← refsIn (Image.pool v) a; return (a,b)) := by
  cases h : Image.operands v src <;> simp [Image.references, refsIn,h,bind,Except.bind]
#print axioms operandEquation
