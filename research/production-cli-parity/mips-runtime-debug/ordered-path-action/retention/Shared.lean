import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView
def checkOrderedPath (src out : ByteArray) (tag : Nat) (name : Option ByteArray) (why : String) : Except String Unit := do
  retainMipsRoles src out (some (setPathRefs tag name))
  need ((← mipsPathVersions src) == (← mipsPathVersions out) && (← mipsPathObjects src) == (← mipsPathObjects out)) why

theorem prefix_bind (src out : ByteArray) (tag : Nat) (name : Option ByteArray) (why : String) (next : Unit → Except String α) :
    (checkOrderedPath src out tag name why >>= next) = (do
      retainMipsRoles src out (some (setPathRefs tag name))
      need ((← mipsPathVersions src) == (← mipsPathVersions out) &&
        (← mipsPathObjects src) == (← mipsPathObjects out)) why
      next ()) := by
  unfold checkOrderedPath
  simp only [bind_assoc]

#print axioms prefix_bind
end Patchelf.Elf.ClassView
