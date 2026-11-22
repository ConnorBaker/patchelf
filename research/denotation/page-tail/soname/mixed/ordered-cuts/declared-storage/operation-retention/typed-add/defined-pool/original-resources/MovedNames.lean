import Occurrence
import DefinedRoles
open Patchelf Elf ClassView MappedPathSet CLI
namespace DefinedPool

theorem stored {p : StringTable} (h : p.lookup i = some n) :
    p.bytes.extract i (i+n.size+1) = n.push 0 := by
  obtain ⟨last,content⟩ := StringTable.lookup_window h
  obtain ⟨bound,zero⟩ := getElem?_eq_some_iff.mp last
  rw [ByteArray.extract_eq_extract_append_extract (i+n.size) (by omega) (by omega),
    content,ByteArray.extract_add_one (by omega),ByteArray.append_toByteArray_singleton]
  congr 1

/-- Within a moved (or subsequently partially cleared) string pool, a Verdaux
reads its own relative index through its first NUL. This permits different
section indices, file positions, file and pool sizes and all unrelated pool bytes. -/
theorem movedReads (old : definitionNames f rows count oldPool = .ok names)
    (tbl : area.table.bytes dst=rows) (cnt : area.count=count)
    (elected : target.view.definitionArea dst=.ok area) (fmt : target.view.format=f)
    (mapped : ∀ w ∈ target.worlds, ∀ r ∈ w.2, Roots dst target area r)
    (namesFrame : ∀ x ∈ names, (area.strings.bytes dst).extract x.1 (x.1 + x.2.size + 1) =
        oldPool.bytes.extract x.1 (x.1 + x.2.size + 1)) :
    definedPoolReads dst target = .ok (⟨area.index,rows,names⟩,
      area.table :: names.toList.map (fun (i,n) => versionNameSpan area.strings i n)) := by
  apply acquired elected _ mapped
  have same := retainedNames old (newPool := ⟨area.strings.bytes dst⟩) (fun x hx seen => by
    have h := stored seen
    exact (StringTable.lookup_of_stored_bytes _ _ _ ((namesFrame x hx).trans h)).trans
      ((StringTable.lookup_of_stored_bytes _ _ _ h).symm.trans seen))
  simp [DefinitionArea.denote,tbl,fmt,cnt,same,bind,Except.bind,pure,Except.pure]

end DefinedPool
