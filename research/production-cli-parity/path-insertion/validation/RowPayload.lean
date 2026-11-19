import Bound
import TypedTables
import TypedPayload
import SourceStage
import DecodedFrame

namespace Patchelf.Research.ProductionInsertion
open Elf Elf.Layout Elf.ClassView SourceStage ClassWrites ProductionRemoval

/-- The exact section-header lookup used by sectionsFromShdrs. -/
abbrev wireSection (b : ByteArray) (h : ElfHeader) (i : Nat) :=
  Decode.decodeShdr b (h.shoff.val+i*64)

private theorem actual_row (b : ByteArray) (h : ElfHeader) (i : Fin (sourceFile b h).sections.size) :
    (sourceFile b h).sections[i.val] = sectionFromShdr b (wireSection b h i) := by
  simp only [sourceFile, sectionsFromShdrs, Array.getElem_map, Decode.decodeShdrs_getElem, wireSection]

private theorem sameSlice (a b : ByteArray) (off len : Nat) (size : a.size = b.size)
    (bytes : ∀ j, off ≤ j → j < off+len → j < a.size → a[j]? = b[j]?) :
    Reader.readBytes a off len = Reader.readBytes b off len := by
  apply ByteArray.ext_getElem
  · simp [Reader.readBytes, size]
  · intro k ka kb
    simp only [Reader.readBytes, ByteArray.size_extract] at ka kb
    have ha : off+k < a.size := by omega
    have hb : off+k < b.size := by omega
    have eq := bytes (off+k) (by omega) (by omega) ha
    simpa only [getElem?_pos a (off+k) ha, getElem?_pos b (off+k) hb, Option.some.injEq,
      Reader.readBytes, ByteArray.getElem_extract] using eq

/-- Use the available source bytes in a section's *declared* physical extent.
    NOBITS, empty/absent backing, the moved pool and the edited table impose
    no separation conditions. A decoded DYNAMIC array can be shorter than
    its physical declaration. -/
def sectionPayloadRoom (src : ByteArray) (h : ElfHeader) (g : Growth (sourceFile src h))
    (v : View) (p : PathPlacement) (payload : ByteArray) : Prop :=
  ∀ i : Fin (sourceFile src h).sections.size, i ≠ g.pool → i ≠ g.dynamic →
    let r := wireSection src h i
    r.type ≠ ShType.SHT_NOBITS →
    ∀ j, r.offset.val ≤ j → j < r.offset.val+r.size.val → j < src.size →
      (j < p.off ∨ p.off+payload.size ≤ j) ∧
      ∀ a ∈ p.assignments v, j < a.span.pos ∨ a.span.pos+a.span.len ≤ j

/-- Field correspondence supplied separately by the typed SHT decoder proof.
    These are raw header projections, before parsing or validating output. -/
structure PayloadHeaders (src dst : ByteArray) (h : ElfHeader) (g : Growth (sourceFile src h))
    (pos length : Nat) : Prop where
  names : ∀ i : Fin (sourceFile src h).sections.size, (wireSection dst h i).name = (wireSection src h i).name
  kinds : ∀ i : Fin (sourceFile src h).sections.size, (wireSection dst h i).type = (wireSection src h i).type
  offsets : ∀ i : Fin (sourceFile src h).sections.size, (wireSection dst h i).offset.val =
    if i=g.pool then pos else (wireSection src h i).offset.val
  sizes : ∀ i : Fin (sourceFile src h).sections.size, (wireSection dst h i).size.val =
    if i=g.pool then length else (wireSection src h i).size.val

/-- Project the class writer's certified SHT rows at the parser's own
    coordinates. The two equalities identify the elected source occurrence
    and the length passed to the section-header writer. -/
theorem payloadHeaders_of_tables {src dst : ByteArray} {h : ElfHeader} {g : Growth (sourceFile src h)}
    {p : PathPlacement} {length : Nat} (t : TypedTables.Tables p src dst h)
    (pool : p.ds = g.pool.val) (len : p.poolSize = length) :
    PayloadHeaders src dst h g p.off length := by
  have row (i : Fin (sourceFile src h).sections.size) :
      wireSection dst h i = TypedTables.shAfter p i (wireSection src h i) :=
    t.shdr i (by simpa only [sourceFile, sectionsFromShdrs, Array.size_map, Decode.decodeShdrs_size] using i.isLt)
  constructor <;> intro i <;> rw [row i] <;> by_cases own : i=g.pool
  all_goals first
    | subst i; simp [TypedTables.shAfter,pool,len]
    | have ne : i.val ≠ g.pool.val := fun eq => own (Fin.ext eq)
      simp [TypedTables.shAfter,pool,ne,own]

private def assemble {src dst : ByteArray} {h : ElfHeader} {g : Growth (sourceFile src h)}
    {payload : StringTable} {rows : Array DynEntry} {pos : Nat}
    (wire : PayloadHeaders src dst h g pos payload.bytes.size)
    (contents : ∀ i : Fin (sourceFile src h).sections.size,
      decodeSectionContent dst (wireSection dst h i) = if i=g.pool then .strtab payload else
        if i=g.dynamic then .dynamic rows else decodeSectionContent src (wireSection src h i)) :
    PayloadRows (sourceFile src h) (sourceFile dst h) g payload rows := by
  have ns : (sourceFile dst h).sections.size = (sourceFile src h).sections.size := by
    simp [sectionsFromShdrs, Decode.decodeShdrs_size]
  refine ⟨rfl, ns, by simp [Decode.decodePhdrs_size], ?_, ?_⟩
  · intro i
    simp only [Fin.getElem_fin]
    simpa only [sourceFile, sectionsFromShdrs, Array.getElem_map,
      Decode.decodeShdrs_getElem, sectionFromShdr, wireSection] using wire.names i
  · intro i
    simp only [Fin.getElem_fin]
    simpa only [sourceFile, sectionsFromShdrs, Array.getElem_map,
      Decode.decodeShdrs_getElem, sectionFromShdr, wireSection] using contents i

private theorem decodePool (b : ByteArray) (sh : SectionHeader) (k : sh.type = ShType.SHT_STRTAB) :
    decodeSectionContent b sh = .strtab ⟨Reader.readBytes b sh.offset.val sh.size.val⟩ := by
  simp [decodeSectionContent,k,Decode.decodeStringTable,ShType.SHT_STRTAB,ShType.SHT_NOBITS]

private theorem decodeTable (b : ByteArray) (sh : SectionHeader) (k : sh.type = ShType.SHT_DYNAMIC) :
    decodeSectionContent b sh = .dynamic (Decode.decodeDynamic b sh.offset.val (sh.size.val / Layout.dynEntrySize)) := by
  simp [decodeSectionContent,k,ShType.SHT_DYNAMIC,ShType.SHT_STRTAB,ShType.SHT_NOBITS]

private theorem roleKind {src : ByteArray} {h : ElfHeader} (i : Fin (sourceFile src h).sections.size)
    {c : SectionContent} (role : (sourceFile src h).sections[i].content = c) :
    (wireSection src h i).type = c.type := by
  simp only [Fin.getElem_fin] at role
  rw [actual_row src h i] at role
  exact (sectionFromShdr_type src _).symm.trans (congrArg SectionContent.type role)

/-- Identify the bytes actually appended by the class writer with the typed
    string-table operation, from the source pool's declared file binding. -/
theorem class_payload_eq {src : ByteArray} {h : ElfHeader} {g : Growth (sourceFile src h)}
    {str : StringTable} {old : Array DynEntry} (roles : Roles (sourceFile src h) g str old)
    (pool : ClassView.Section) (s : String)
    (binding : pool.file = ⟨(wireSection src h g.pool).offset.val,(wireSection src h g.pool).size.val⟩) :
    pool.file.bytes src ++ s.toUTF8.push 0 = (str.append s).1.bytes := by
  have rk : (wireSection src h g.pool).type = ShType.SHT_STRTAB := roleKind g.pool roles.poolContent
  have r := roles.poolContent
  simp only [Fin.getElem_fin,actual_row src h g.pool,sectionFromShdr] at r
  rw [decodePool _ _ rk] at r
  cases SectionContent.strtab.inj r
  rw [binding]
  apply ByteArray.ext
  simp only [Span.bytes,Reader.readBytes,StringTable.append, ByteArray.data_append, ByteArray.data_push, Array.push_eq_append,Array.append_assoc]

/-- Produce the content relation on the ordinary parser's real sections. The
    scalar buffer is determined by originalStage and its source resources.
    Beyond the independently established SHT correspondence, only the actual
    changed DYNAMIC rows require a separate decoder proof. -/
def original_payload_rows (src staged : ByteArray) (h : ElfHeader)
    (g : Growth (sourceFile src h)) (v : View) (p : PathPlacement) (pool : ClassView.Section)
    (str : StringTable) (s : String) (old rows : Array DynEntry)
    (roles : Roles (sourceFile src h) g str old)
    (free : FreeOwners v src p.ds)
    (fit : ∀ a ∈ p.assignments v, Fits a.schema a.base src.size a.slot a.value)
    (inside : p.off+(str.append s).1.bytes.size ≤ src.size)
    (room : sectionPayloadRoom src h g v p (str.append s).1.bytes)
    (stage : originalStage v src p pool (str.append s).1.bytes = .ok staged)
    (headers : PayloadHeaders src (copyPool (str.append s).1.bytes staged p.off)
      h g p.off (str.append s).1.bytes.size)
    (dynamic : let dst := copyPool (str.append s).1.bytes staged p.off
               let sh := wireSection dst h g.dynamic
               Decode.decodeDynamic dst sh.offset.val (sh.size.val / Layout.dynEntrySize) = rows) :
    PayloadRows (sourceFile src h) (sourceFile (copyPool (str.append s).1.bytes staged p.off) h)
      g (str.append s).1 rows := by
  let payload := (str.append s).1.bytes
  let dst := copyPool payload staged p.off
  have frame : staged.size = src.size ∧ ∀ j,
      (∀ a ∈ p.assignments v, j < a.span.pos ∨ a.span.pos+a.span.len ≤ j) → staged[j]? = src[j]? := by
    obtain ⟨b,run,sz,_,outside⟩ := original_effect v src p pool payload free fit
    rw [stage] at run
    cases run
    exact ⟨sz,outside⟩
  have copyFit : p.off+payload.size ≤ staged.size := by simpa only [frame.1] using inside
  apply assemble headers
  intro i
  by_cases pi : i = g.pool
  · subst i
    rw [if_pos rfl]
    have k' : (wireSection dst h g.pool).type = ShType.SHT_STRTAB :=
      (headers.kinds _).trans (roleKind g.pool roles.poolContent)
    rw [decodePool _ _ k']
    have ext := copied_pool payload staged p.off (by omega)
    have off := headers.offsets g.pool
    have sz := headers.sizes g.pool
    change SectionContent.strtab ⟨Reader.readBytes dst (wireSection dst h g.pool).offset.val
        (wireSection dst h g.pool).size.val⟩ = _
    rw [off,sz, if_pos rfl, if_pos rfl]
    exact congrArg (fun b => SectionContent.strtab ⟨b⟩) ext
  · rw [if_neg pi]
    by_cases di : i = g.dynamic
    · subst i
      rw [if_pos rfl]
      have k' : (wireSection dst h g.dynamic).type = ShType.SHT_DYNAMIC :=
        (headers.kinds _).trans (roleKind g.dynamic roles.dynContent)
      rw [decodeTable _ _ k']
      exact congrArg SectionContent.dynamic dynamic
    · rw [if_neg di]
      apply decodeSectionContent_frame
      · exact headers.kinds i
      · exact congrArg ByteSize.mk (by simpa only [if_neg pi] using headers.sizes i)
      · intro notBss
        have nb := fun e => notBss ((headers.kinds i).trans e)
        have off := headers.offsets i
        have sz := headers.sizes i
        simp only [if_neg pi] at off sz
        rw [off,sz]
        apply sameSlice
        · exact (copy_size payload staged p.off copyFit).trans frame.1
        · intro j lo hi available
          have inSrc : j < src.size := (copy_size payload staged p.off copyFit).trans frame.1 ▸ available
          obtain ⟨pc,sc⟩ := room i pi di nb j lo hi inSrc
          exact (copy_frame payload staged p.off j copyFit pc).trans (frame.2 j sc)

end Patchelf.Research.ProductionInsertion
