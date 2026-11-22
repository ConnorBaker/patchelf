import LayoutInputs
open Patchelf Elf Encoder ClassView MappedPathSet CLI
namespace TypedPlaced

private theorem appendedReads (e : ElfFile) (h : ElfHeader) (ps : Array ProgramHeader)
    (mask : Array Bool) (off addr : Nat) (nameTable : h.shstrndx=e.header.shstrndx) :
    e.SameSectionReads ⟨h,ps,(appendStaleSections e.sections mask off addr).1⟩ where
  count := PlaceFold.size_eq _ _
  nameTable := nameTable
  row := appendStaleSections_field_eq _ _ _ _ (fun s => (s.name,s.content)) (fun _ _ => rfl)

private theorem growth (e : ElfFile) (page : Option Nat) (mask : Array Bool) (shared : Bool)
    (valid : e.IsValid) (room : e.phdrs.size+1<UInt16.size) :
    let t := growEOFWith page e (some mask) shared
    e.SameSectionReads t ∧ t.IsValid := by
  let P (t : ElfFile) := e.SameSectionReads t ∧ t.IsValid
  change P _
  have branch (c : Prop) [Decidable c] (a b : ElfFile) (ha : P a) (hb : P b) : P (if c then a else b) := by split <;> assumption
  have withReads {t : ElfFile} (r : e.SameSectionReads t) (c : t.headerCountsConsistent) :=
    And.intro r (r.valid valid c)
  have fresh (stale off addr align access table) :
      e.SameSectionReads (freshLoadAt e stale off addr align access table) ∧
      (freshLoadAt e stale off addr align access table).IsValid := by
    refine withReads ?_ ?_
    · unfold freshLoadAt
      apply appendedReads
      rfl
    obtain ⟨_,rest⟩ := valid.header_counts
    cases table <;>
      simpa only [ElfFile.headerCountsConsistent,freshLoadAt,Array.size_push,
        updatePhdrsAfterMove_size,retargetPtPhdr,Array.size_map,appendStaleSections,
        PlaceFold.size_eq] using And.intro (show (e.phdrs.size+1).toUInt16.toNat=e.phdrs.size+1 from
          Nat.mod_eq_of_lt room) rest
  unfold growEOFWith
  simp only [Bool.false_eq_true,if_false]
  cases lastPtLoadIdx e.phdrs with
  | none => exact withReads (layoutForEncoding_sectionReads e) (layoutForEncoding_headerCounts e valid.header_counts)
  | some idx =>
    apply branch
    · apply branch
      · apply fresh
      · unfold freshTableAt
        apply fresh
    · refine withReads ?_ ?_
      · unfold extendLoadAt
        apply appendedReads
        rfl
      · simpa only [ElfFile.headerCountsConsistent,extendLoadAt,appendStaleSections,PlaceFold.size_eq,
          updatePhdrsAfterMove_size] using valid.header_counts

private theorem singleton {α : Type} (p : α → Prop) (xs : Array (Elf.Section × Nat))
    (one : Elf.Section → Nat → α) (other : α) (yes : ∀ s i, p (one s i)) (no : p other) :
    p (placedAddress.match_4 (fun _ => α) xs one (fun _ => other)) := by
  rcases xs with ⟨xs⟩
  cases xs with
  | nil => exact no
  | cons x xs =>
    obtain ⟨s,i⟩ := x
    cases xs with
    | nil => exact yes s i
    | cons y ys => exact no

private theorem addressTag (before after : ElfFile) (r : DynEntry) :
    (placedAddress before after r).tag=r.tag := by
  delta placedAddress
  dsimp only [Id.run,bind,pure]
  split
  · exact syncDtAddrEntry_tag _ _
  · apply singleton (fun x : DynEntry => x.tag = r.tag)
    · intro s i
      cases after.sections[i]? <;> dsimp only <;> first | rfl | split <;> rfl
    · rfl

private theorem addressValue (before after : ElfFile) (r : DynEntry) (ref : r.isStringRef=true) :
    (placedAddress before after r).value=r.value := by
  have inactive : (r.tag == .jmprel || r.tag == .rela || r.tag == .rel || r.tag.encode == 36)=false := by
    rcases (DynEntry.isStringRef_iff r).mp ref with t|t|t|t <;> rw [t] <;> decide
  delta placedAddress
  dsimp only [Id.run,bind,pure]
  rw [if_pos (by rw [inactive]; decide)]
  exact syncDtAddrEntry_value_of_stringRef after r ref

private theorem syncValid (before t : ElfFile) (v : t.IsValid) (ds : StringTable)
    (has : t.dynstr=some ds) : (syncDtAddrTagsInFile t (placedAddress before t)).IsValid := by
  unfold syncDtAddrTagsInFile
  cases i : t.dynamicIdx <;> cases d : t.dynamic <;> try exact v
  rename_i idx rows
  change (if _h : idx < t.sections.size then t.updateSectionContent idx (.dynamic (rows.map _)) else t).IsValid
  by_cases inside : idx < t.sections.size
  · rw [dif_pos inside]
    exact t.valid_mapDynamic v ds _ _ has d i ‹_› _ (addressTag before t) (addressValue before t)
  · rw [dif_neg inside]
    exact v

theorem layout_valid (o : Options) (e : ElfFile) (s : PathNameSource) (v : ValidElfFile) (raw : ByteArray)
    (good : (Adapter.toElfFile e (replacePathAt v true raw none)).IsValid)
    {ds : StringTable} (has : (Adapter.toElfFile e (replacePathAt v true raw none)).dynstr=some ds)
    (room : (Adapter.toElfFile e (replacePathAt v true raw none)).phdrs.size+1<UInt16.size) :
    (layout o e s v raw).IsValid := by
  let edited := Adapter.toElfFile e (replacePathAt v true raw none)
  let tree := syncDtStrszInFile edited
  let mask := edited.sections.mapIdx fun i _ => some i == e.dynstrIdx
  let page := some (s.worlds.foldl (fun p w => max p w.1) (o.pageSize.getD 0))
  let grown := growEOFWith page tree (some mask) true
  have ⟨reads,ok⟩ := growth tree page mask true (syncDtStrszInFile_preserves_valid _ good)
    (by simpa only [tree,syncDtStrszInFile_phdrs] using room)
  have pool : grown.dynstr=some ds := reads.dynstr.trans ((syncDtStrszInFile_dynstr_eq edited).trans has)
  let placed := prepLayoutForEncodeWith page tree (some mask) (fun t => syncDtAddrTagsInFile t (placedAddress e t)) true
  have pv : placed.IsValid := RelocateSymbols.valid (ProgramTablePlacement.valid (syncValid e grown ok _ pool))
  have copy (ps : Array ProgramHeader) (size : ps.size=placed.phdrs.size) :
      ({placed with phdrs := ps} : ElfFile).IsValid := by
    apply ElfFile.SameSectionReads.valid (src:=placed) (dst:={placed with phdrs := ps}) ⟨rfl,rfl,fun _ _ _ => rfl⟩ pv
    simpa only [ElfFile.headerCountsConsistent,size] using pv.header_counts
  unfold layout
  apply copy
  cases z : o.pageSize <;> simp [placed,page,tree,edited,mask,z]

end TypedPlaced
#print axioms TypedPlaced.layout_valid
