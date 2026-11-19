import Compact
import Patchelf.CLI.Flags

namespace Patchelf.Research.ProductionRemoval
open Elf CLI

private def reads (bs : ByteArray) (off : Nat) (xs : Array DynEntry) : Prop :=
  ∀ i, (hi : i < xs.size) → Decode.decodeDynEntry bs (off+i*16) = xs[i]

private theorem reads_push (bs : ByteArray) (off : Nat) (xs : Array DynEntry)
    (h : reads bs off xs) :
    reads bs off (xs.push (Decode.decodeDynEntry bs (off+xs.size*16))) := by
  intro i hi
  by_cases old : i < xs.size
  · simpa [Array.getElem_push_lt old] using h i old
  · have eq : i=xs.size := by simp only [Array.size_push] at hi; omega
    subst i
    simp

private theorem decoded_reads (bs : ByteArray) (off cap : Nat) :
    reads bs off (Decode.decodeDynamic bs off cap) := by
  have loop (k i : Nat) (xs : Array DynEntry) (fuel : cap ≤ i+k) (sz : xs.size = i)
      (h : reads bs off xs) : reads bs off (Decode.decodeDynamicLoop bs off cap i xs) := by
    induction k generalizing i xs with
    | zero => rw [Decode.decodeDynamicLoop, dif_pos (by omega)]; exact h
    | succ k ih =>
      rw [Decode.decodeDynamicLoop]
      split
      · exact h
      · have next := reads_push bs off xs h
        rw [sz] at next
        dsimp only
        split
        · exact next
        · exact ih (i+1) _ (by omega) (by simp [sz]) next
  exact loop cap 0 #[] (by omega) rfl (by simp [reads])

/-- Each typed DYNAMIC occurrence came from its physical source row.
The early-stop decoder may return fewer rows than the declared capacity. -/
theorem decoded_entry (bs : ByteArray) (off cap : Nat) (i : Nat)
    (hi : i < (Decode.decodeDynamic bs off cap).size) :
    Decode.decodeDynEntry bs (off+i*16) = (Decode.decodeDynamic bs off cap)[i] :=
  decoded_reads bs off cap i hi

/-- Unfolding the actual source parser establishes the production file presented
to flagRunActions. This is only notation for its three existing decoded fields. -/
abbrev sourceFile (input : ByteArray) (h : ElfHeader) : ElfFile :=
  ⟨h, Decode.decodePhdrs input h.phoff.val h.phnum.toNat,
    sectionsFromShdrs input (Decode.decodeShdrs input h.shoff.val h.shnum.toNat)⟩

theorem parsed_source (bs : ByteArray) (h : ElfHeader) (header : Parse.parseHeader bs = .ok h)
    (valid : (sourceFile bs h).IsValid) :
    parse bs = .ok ⟨sourceFile bs h, valid⟩ := by
  simp only [parse, header, Bind.bind, Except.bind]
  exact dif_pos valid

/-- The declared source section and program origin are read from the file's
actual decoded header tables. The source may have more runtime capacity than
the selected section as long as both readers reach the observed terminator. -/
theorem parsed_compaction (bs : ByteArray) (h : ElfHeader)
    (header : Parse.parseHeader bs = .ok h) (valid : (sourceFile bs h).IsValid)
    (i : Nat) (sh : SectionHeader) (p : ProgramHeader) (n : Nat)
    (selected : (sourceFile bs h).dynamicIdx = some i)
    (decl : (Decode.decodeShdrs bs h.shoff.val h.shnum.toNat)[i]? = some sh)
    (kind : sh.type = Layout.ShType.SHT_DYNAMIC)
    (ph : (sourceFile bs h).phdrs.find? (·.type == Layout.PhType.PT_DYNAMIC) = some p)
    (agree : (sourceFile bs h).ptDynamicAgreement)
    (fit : sh.offset.val+n*16+16 ≤ bs.size) (room : n < p.filesz.val/16)
    (rs : Array DynEntry)
    (shape : Decode.decodeDynamic bs sh.offset.val (sh.size.val/16) = rs)
    (len : rs.size = n+2)
    (kept : ∀ j, (hj : j<n) → (rs[j]'(by omega)).tag ≠ .null ∧
      (rs[j]'(by omega)).isRpathish = false)
    (path : (rs[n]'(by omega)).isRpathish = true)
    (term : (rs[n+1]'(by omega)).tag = .null) :
    ∃ pe out, parse bs = .ok pe ∧ pe.elf.dynamic = some rs ∧
      (p.filesz.val/16 = sh.size.val/16 →
        Decode.decodeDynamic bs p.offset.val (p.filesz.val/16) = rs) ∧
      compactDynamicRows bs pe.elf (pure ·.isRpathish) = .ok (.bytes out) ∧
      out.size = bs.size ∧
      Decode.decodeDynamic out p.offset.val (p.filesz.val/16) = (rs.extract 0 n).push ⟨.null,0⟩ ∧
      ∀ r, r<bs.size → (r < p.offset.val+n*16 ∨ p.offset.val+n*16+16 ≤ r) →
        Reader.readU8 out r = Reader.readU8 bs r := by
  let e := sourceFile bs h
  let s := sectionFromShdr bs sh
  have atSec : e.sections[i]? = some s := by
    change ((Decode.decodeShdrs bs h.shoff.val h.shnum.toNat).map (sectionFromShdr bs))[i]? = _
    simp [Array.getElem?_map,decl,s]
  obtain ⟨hi, hsec⟩ := Array.getElem?_eq_some_iff.mp atSec
  have content : s.content = .dynamic rs := by
    simp [s, sectionFromShdr, decodeSectionContent, kind, Layout.dynEntrySize, shape,
      show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_NOBITS by decide,
      show Layout.ShType.SHT_DYNAMIC ≠ Layout.ShType.SHT_STRTAB by decide]
  have dyn : e.dynamic = some rs := by
    simp [ElfFile.dynamic, ElfFile.contentAt, show e.dynamicIdx = some i from selected,hi,hsec,content]
  have p_mem := Array.mem_of_find?_eq_some ph
  obtain ⟨j,hj,hp⟩ := Array.mem_iff_getElem.mp p_mem
  have p_kind : p.type = Layout.PhType.PT_DYNAMIC := by
    simpa using Array.find?_some ph
  have origin : p.offset = s.offset := by
    unfold ElfFile.ptDynamicAgreement at agree
    rw [selected] at agree
    have eq : (e.phdrs[j]'hj).offset = (e.sections[i]'hi).offset := agree hi j hj (hp ▸ p_kind)
    rwa [hp,hsec] at eq
  obtain ⟨out, res, extent, result, frame⟩ :=
    compact_readback bs e s rs n (p.filesz.val/16) dyn
      (by simp [show e.dynamicIdx = some i from selected,atSec]) len kept path term fit room
      (fun j hj => by
        have all := decoded_reads bs sh.offset.val (sh.size.val/16)
        rw [shape] at all
        exact all j (by omega))
  exact ⟨⟨e,valid⟩,out, parsed_source bs h header valid,dyn,
    fun eq => by simpa only [eq,origin] using shape,res,extent,
    by simpa only [origin] using result,by simpa only [origin] using frame⟩

/-- The actual IO string lookup in the flag driver sees the one path and no
other flavor, given the selected named source string table and its lookup. -/
theorem flag_path_strings (e : ElfFile) (preRows : Array DynEntry) (path stop : DynEntry)
    (rows : e.dynamic = some ((preRows.push path).push stop))
    (only : ∀ r ∈ preRows.toList, r.tag ≠ .rpath ∧ r.tag ≠ .runpath)
    (isPath : path.tag = .rpath ∨ path.tag = .runpath)
    (isStop : stop.tag = .null)
    (ds : StringTable) (pool : e.dynstr = some ds)
    (text : ByteArray) (lookup : ds.lookup path.value.toNat = some text) :
    (flagDynStrings e path.tag = pure [text]) ∧
    (∀ t, (t = .rpath ∨ t = .runpath) → t ≠ path.tag → flagDynStrings e t = pure []) := by
  have pre (t : DynTag) (ht : t = .rpath ∨ t = .runpath) :
      preRows.toList.filter (·.tag == t) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    rcases ht with rfl | rfl
    · simpa using (only r hr).1
    · simpa using (only r hr).2
  have empty : ∀ t, (t = .rpath ∨ t = .runpath) → stop.tag ≠ t := by
    intro t ht
    rcases ht with rfl | rfl <;> simp [isStop]
  constructor
  · simp [flagDynStrings,rows,pool,pre _ isPath,empty _ isPath,lookup,List.mapM,List.mapM.loop]
    rfl
  · intro t ht ne
    simp [flagDynStrings,rows,pool,pre _ ht,empty _ ht,Ne.symm ne,List.mapM,List.mapM.loop]

theorem flag_cache_absent (s : FlagFileState)
    (absent : s.parsed.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none) :
    flagDropResolutionCache.run s = pure ((),s) := by
  have noCache : ResolutionCache.removeWithProgramMap s.bytes s.parsed.elf =
      .ok (s.bytes, pure) := by
    unfold ResolutionCache.removeWithProgramMap
    rw [absent]
    rfl
  have pureIO {α β : Type} (a : α) (f : α → IO β) :
      (pure a >>= f : IO β) = f a := rfl
  have same (b : ByteArray) : (b == b) = true := by
    cases b with
    | mk data => change (data == data) = true; simp
  simp [flagDropResolutionCache, noCache, IO.ofExcept, flagStep, pureIO, same]

#print axioms reads
#print axioms reads_push
#print axioms decoded_reads
#print axioms sourceFile
#print axioms parsed_source
#print axioms parsed_compaction
#print axioms flag_path_strings
#print axioms flag_cache_absent

end Patchelf.Research.ProductionRemoval
