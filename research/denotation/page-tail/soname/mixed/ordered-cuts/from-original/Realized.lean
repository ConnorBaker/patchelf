import Placement
open Patchelf Elf ClassView Encoder Writer CLI MappedPathSet
namespace OriginalField
/-- The selected product's actual placement at the source-derived cut, prior to suffix and symbol reads. -/
theorem realized (src : ByteArray) (e edited : ElfFile) (s : PathNameSource)
    (i k pool d : Nat) (area : Span) (rows : Array DynEntry) (originalReads : List Span)
    (l : ElfFile) (shape : layout e edited s=l)
    (elected : table l i=some (d,area,i,rows,(⟨.runpath,pool.toUInt64⟩ : DynEntry)))
    (owned : objectProtectionAt src s (pure [tail src e,area])=.ok originalReads)
    (choose : (if (agrees src area (relativeReads area originalReads).eraseDups (rows.eraseIdxIfInBounds i) ⟨.runpath,pool.toUInt64⟩ i)
        then some i else (List.range (rows.eraseIdxIfInBounds i).size).find? (agrees src area (relativeReads area originalReads).eraseDups (rows.eraseIdxIfInBounds i) ⟨.runpath,pool.toUInt64⟩)) = some k) :
    placedStringPool {} src e edited s (some i) =
      finish src e originalReads (if agrees src area (relativeReads area originalReads).eraseDups
        (rows.eraseIdxIfInBounds i) ⟨.runpath,pool.toUInt64⟩ i then l else l.updateSectionContent d (.dynamic
        ((rows.eraseIdxIfInBounds i).insertIdxIfInBounds k ⟨.runpath,pool.toUInt64⟩))) := by
  unfold placedStringPool
  change (do
    let t := table (layout e edited s) i
    let reads ← objectProtectionAt src s (pure (tail src e :: t.toList.map (fun (x : Nat × Span × Nat × Array DynEntry × DynEntry) => x.2.1)))
    let mut l := layout e edited s
    if let some (d,area,i,rows,row) := t then
      let keep := rows.eraseIdxIfInBounds i
      let accepts := agrees src area (relativeReads area reads).eraseDups keep row
      if !accepts i then
        let some cut := (List.range keep.size).find? accepts | throw "no cut retains initialized table bytes"
        l := l.updateSectionContent d (.dynamic (keep.insertIdxIfInBounds cut row))
    finish src e reads {l with phdrs := (layout e edited s).phdrs}) = _
  rw [shape,elected]
  change objectProtectionAt src s (.ok [tail src e,area])=.ok originalReads at owned
  simp only [Option.toList_some,List.map_cons,List.map_nil,pure,Except.pure,owned,bind,Except.bind]
  cases hit : agrees src area (relativeReads area originalReads).eraseDups (rows.eraseIdxIfInBounds i)
      ⟨.runpath,pool.toUInt64⟩ i
  · simp only [hit,Bool.false_eq_true,if_false] at choose
    simp only [Bool.not_false,if_true,choose,Bool.false_eq_true,if_false]
    congr 1
    generalize h : l.updateSectionContent d _ = updated
    have ph := ElfFile.updateSectionContent_phdrs l d (.dynamic ((rows.eraseIdxIfInBounds i).insertIdxIfInBounds k ⟨.runpath,pool.toUInt64⟩))
    rw [h] at ph
    cases updated
    simp_all
  · simp

end OriginalField
