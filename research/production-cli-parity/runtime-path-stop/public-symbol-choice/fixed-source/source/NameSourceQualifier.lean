import NameAdmission
import NameSectionAdmission

namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.Soname NameWalk

structure ChangedNames (src : ByteArray) (r : Read) where
  roots : FixedPair r.head.v src (emit src (r.words src))
  sections : SectionsKeep r.head.v r.head.v.format src (emit src (r.words src))
  worlds : ∀ w ∈ roots.worlds, ∀ origin ∈ w.2.2,
    Nonempty (RolePair r.head.v.format r.head.v src (emit src (r.words src)) w.2.1 origin)

def nameResources (reading : read src = .ok r)
    (lic : Licensed src (r.words src) (r.frame src)) (counts : CountsFrame r.head.v src (r.words src)) :
    Except String (ChangedNames src r) := do
  let roots ← fixedPair reading lic
  let ⟨sections⟩ ← qualifySections r.head.v src (r.words src)
  let ⟨worlds⟩ ← collect (fun (w : World) => collect (fun origin => do
    let seen ← rolePair r.head.v src (r.words src) counts w.2.1 origin
    return ⟨Nonempty.intro seen⟩) w.2.2) roots.worlds
  return ⟨roots,sections,worlds⟩

inductive NameEvidence (src : ByteArray) (r : Read) where
  | absent (none : r.rows.all DynamicRows.retained = true)
      (names : PathSymbolNames) (seen : pathSymbolNames src = .ok (some names))
  | edit (present : r.rows.all DynamicRows.retained ≠ true)
      (licensed : Licensed src (r.words src) (r.frame src)) (inputs : ChangedNames src r)

def qualifyNames (counts : ∀ v src ws, CountsFrame v src ws) (src : ByteArray) :
    Except String (Σ r, PLift (read src = .ok r) × NameEvidence src r) := do
  let ⟨r,reading⟩ ← marked (read src)
  if absent : r.rows.all DynamicRows.retained then
    let ⟨names,old⟩ ← marked (pathSymbolNames src)
    match hn : names with
    | some n => return ⟨r,⟨reading⟩,.absent absent n (hn ▸ old)⟩
    | none => throw "symbol observation inactive"
  else
    let ⟨lic⟩ ← demand (Licensed src (r.words src) (r.frame src)) "removal conflicts with source"
    let inputs ← nameResources reading lic (counts r.head.v src (r.words src))
    return ⟨r,⟨reading⟩,.edit absent lic inputs⟩
end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.qualifyNames
