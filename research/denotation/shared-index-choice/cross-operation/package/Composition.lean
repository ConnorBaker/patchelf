import Patchelf.Elf.DynamicSection

namespace Patchelf.Elf.DynamicSection

/-- A path mode and an ordered dependency substitution act on independent readings
    of a fixed string pool, including duplicate offsets and stored empty names. -/
theorem path_replace_commute (d : DynamicSection ds) (force : Bool)
    (path replacement : Fin ds.size) (oldName : ByteArray) :
    (d.setRpathTag force path).replaceNeededBy oldName replacement =
      (d.replaceNeededBy oldName replacement).setRpathTag force path := by
  cases force <;> rfl

/-- The caller-visible observations of this typed fragment. -/
def readsAs (d out : DynamicSection ds) (oldName newName wantedPath : ByteArray) : Prop :=
  out.runpath.bind ds.lookup = some wantedPath ∧ out.rpath = none ∧
  out.needed.map ds.lookup =
    (d.needed.map ds.lookup).map (fun name => if name = some oldName then some newName else name)

/-- Only the two offered referents are constrained. All original ordinals, including
    any failed lookups, are observed through the same executable pool lookup. -/
theorem path_replace_readback (d : DynamicSection ds)
    (path replacement : Fin ds.size) (oldName newName wantedPath : ByteArray)
    (hp : ds.lookup path = some wantedPath) (hn : ds.lookup replacement = some newName) :
    let out := (d.setRpathTag false path).replaceNeededBy oldName replacement
    readsAs d out oldName newName wantedPath := by
  refine ⟨hp, rfl, ?_⟩
  simp only [replaceNeededBy, setRpathTag, Bool.false_eq_true, ↓reduceIte, Array.map_map]
  apply Array.map_congr_left
  intro i _
  cases h : ds.lookup i with
  | none => simp [h]
  | some bytes =>
    by_cases eq : bytes = oldName <;> simp [h, eq, hn]

/-- Search the actual first-NUL reader, including spellings inside other strings. -/
private def spelling (ds : StringSection) (text : ByteArray) (existsAt : ∃ i, ds.lookup i = some text) :
    {i : Fin ds.size // ds.lookup i = some text} :=
  let found := (List.finRange ds.size).find? fun i => decide (ds.lookup i = some text)
  have ok : found.isSome := by simpa [found, List.isSome_find?, List.any_eq_true] using existsAt
  ⟨found.get ok, of_decide_eq_true (List.find?_some (p := fun i => decide (ds.lookup i = some text)) (Option.some_get ok).symm)⟩

/-- Compute a section satisfying both observations from original spelling availability. -/
def realizePathReplacement (d : DynamicSection ds) (oldName newName wantedPath : ByteArray)
    (pathAvailable : ∃ i, ds.lookup i = some wantedPath)
    (nameAvailable : ∃ i, ds.lookup i = some newName) :
    {out : DynamicSection ds // readsAs d out oldName newName wantedPath} :=
  let p := spelling ds wantedPath pathAvailable
  let n := spelling ds newName nameAvailable
  ⟨(d.setRpathTag false p.val).replaceNeededBy oldName n.val,
    path_replace_readback d p.val n.val oldName newName wantedPath p.property n.property⟩

#print axioms realizePathReplacement
#print axioms path_replace_commute
#print axioms path_replace_readback
end Patchelf.Elf.DynamicSection
