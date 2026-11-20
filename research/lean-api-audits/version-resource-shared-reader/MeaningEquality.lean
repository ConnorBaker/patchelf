import Patchelf.Elf.PathVersionNeeds
namespace Patchelf.Elf.ClassView.PathVersionNeeds

def before (src : ByteArray) (s : PathNameSource) : Except String Meaning := do
  let linked ← sections src s.view
  let worlds ← s.worlds.mapM fun (page,roles) => do
    return (page,← roles.mapM (role src s.view))
  return (linked,worlds)

theorem semantic_same : atSource = before := by rfl
#print axioms semantic_same
end Patchelf.Elf.ClassView.PathVersionNeeds
