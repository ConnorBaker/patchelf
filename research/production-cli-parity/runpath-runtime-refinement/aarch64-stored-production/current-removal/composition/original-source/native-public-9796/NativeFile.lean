import NativeDynamic
namespace Patchelf.Research.NativeExtents
open Patchelf.Elf ClassView StoredNeeded StoredRunpath Research.Soname

deriving instance DecidableEq for DynEntry

def appendRows (rs : List (Nat × Nat)) (i : Nat) :=
  (rs ++ [(29,i)]).map fun (row : Nat × Nat) => (⟨DynTag.decodeU64 row.1.toUInt64,row.2.toUInt64⟩ : DynEntry)

def terminalAt (src : ByteArray) (base count : Nat) : DynEntry :=
  ⟨.null,Reader.readU64 src (base+count*16+8)⟩

def checkRows (src : ByteArray) (ws : Words) (sh : SectionHeader) (active : List DynEntry) :
    Except String (PLift (Decode.decodeDynamic (emit src ws) sh.offset.val (sh.size.val/16) =
      active.toArray.push (terminalAt src sh.offset.val active.length))) := do
  let base := sh.offset.val
  let n := active.length
  let ⟨fit⟩ ← demand (n < sh.size.val/16) "declared DYNAMIC capacity"
  let ⟨live⟩ ← demand (∀ r ∈ active, r.tag ≠ .null) "early DT_NULL"
  let ⟨lic⟩ ← demand (Licensed src ws (cellSupport ws (scalars base n))) "native DYNAMIC source support"
  let ⟨row⟩ ← demand (∀ j : Fin n, sourceEntry src ws base j.val = active[j.val]) "native row assignment"
  let ⟨last⟩ ← demand (sourceEntry src ws base n = terminalAt src base n) "native residual record"
  have decoded := read_active (emit src ws) base (sh.size.val/16) 0 active (terminalAt src base n) rfl
    #[] (by simpa using fit) (fun k => by simpa using
      (entry_read base n k.val (Nat.le_of_lt k.isLt) lic).trans (row k)) live
    (by simpa using (entry_read base n n (Nat.le_refl _) lic).trans last)
  return ⟨by simpa using decoded⟩

def dataFrame (h : ElfHeader) (ss : Array SectionHeader) : List Span :=
  ⟨0,64⟩ :: phSpan h :: headerSpans h ++
    ((ss.toList.filter fun s => s.type != Layout.ShType.SHT_DYNAMIC &&
      s.type != Layout.ShType.SHT_NOBITS).map payloadSpan)

def modified (src : ByteArray) (active : List DynEntry) (s : SectionHeader) : Elf.Section :=
  let old := sectionFromShdr src s
  if s.type = Layout.ShType.SHT_DYNAMIC then
    {old with content := .dynamic (active.toArray.push (terminalAt src s.offset.val active.length))}
  else old

theorem actualFile (h : ElfHeader) (src : ByteArray) (ws : Words) (active : List DynEntry)
    (lic : Licensed src ws (dataFrame h (originalRows src h)))
    (dyn : ∀ s ∈ originalRows src h, s.type = Layout.ShType.SHT_DYNAMIC →
      Decode.decodeDynamic (emit src ws) s.offset.val (s.size.val/16) =
        active.toArray.push (terminalAt src s.offset.val active.length)) :
    reopened (emit src ws) h = fileWith src h ((originalRows src h).map (modified src active)) := by
  have ph := samePhdrs h lic (mem := by simp [dataFrame])
  have table := sameShdrs h (src := src) (ws := ws) ⟨lic.1,fun s mem => lic.2 s (by simp [dataFrame,mem])⟩
  unfold reopened fileWith sectionsFromShdrs originalRows
  rw [table,ph]
  congr 1
  apply Array.ext
  · simp
  · intro i hi _
    simp only [Array.size_map] at hi
    simp only [Array.getElem_map]
    generalize hs : (Decode.decodeShdrs src h.shoff.val h.shnum.toNat)[i] = s
    have mem : s ∈ originalRows src h := hs ▸ Array.getElem_mem hi
    by_cases hd : s.type = Layout.ShType.SHT_DYNAMIC
    · simp [modified,hd,sectionFromShdr,decodeSectionContent,dyn s mem hd,Layout.dynEntrySize,
        Layout.ShType.SHT_DYNAMIC,Layout.ShType.SHT_NOBITS,Layout.ShType.SHT_STRTAB]
    · rw [modified,if_neg hd]
      apply other_content s hd lic
      intro hn
      simp only [dataFrame,List.mem_cons,List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨s,
        List.mem_filter.mpr ⟨by simpa using mem,by simp [hd,hn]⟩,rfl⟩)

end Patchelf.Research.NativeExtents
