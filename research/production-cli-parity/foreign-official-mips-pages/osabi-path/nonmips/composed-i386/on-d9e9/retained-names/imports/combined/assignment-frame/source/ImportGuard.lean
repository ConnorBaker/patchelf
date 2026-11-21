import ImportCommand
open Patchelf Elf CLI ClassView PathVersionNeeds PoolAppend I386Image
namespace ImportPlacement
local instance : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq
deriving instance ReflBEq for VersionReference.Request
deriving instance ReflBEq for VersionReference.Binding
deriving instance ReflBEq for PathVersionNeeds.Import


local instance : ReflBEq I386Uses where
  rfl := by intro x; cases x with
    | inl a => exact (show (a == a) = true from BEq.rfl)
    | inr b => exact (show (b == b) = true from BEq.rfl)

abbrev Guard (src out : ByteArray) : Except String Unit := do
  need ((← i386Imports src) == (← i386Imports out)) "path edit changes an i386 version requirement or relocated import"

def PreparedGuard (src : ByteArray) (o : Source staged text) (q : Prepared o tag page)
    (s : Sample (q.stage.model o) (rows:=q.rows o)) :
    Except String (PLift (Guard src (q.stage.model o).out=.ok ())) := do
  let ⟨x,sa,sb⟩ ← atPrepared src text (q.stage.model o) (q.rows o) s
  return ⟨by simp [Guard,sa,sb,need,bind,Except.bind,pure,Except.pure]⟩
end ImportPlacement
#print axioms ImportPlacement.PreparedGuard
