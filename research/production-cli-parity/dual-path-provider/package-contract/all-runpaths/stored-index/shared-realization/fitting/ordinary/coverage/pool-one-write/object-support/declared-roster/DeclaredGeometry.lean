import JoinedObjects
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace SingleSource.DeclaredGeometry

abbrev isTable (s : ClassView.Section) := s.kind = 2 ∨ s.kind = 11
abbrev symAt (v : View) (src : ByteArray) (tab : ClassView.Section) (j : Nat) :=
  v.format.field src v.format.symbol (tab.file.pos+j*v.format.symbol.size)
abbrev active (sym : Slot → Nat) :=
  (!(sym .info % 16 != 1 || sym .fileSize == 0 || sym .link == 0)) = true
abbrev ordinaryMarkerAbsent (sym : Slot → Nat) :=
  (sym .info % 16 != 1 || sym .info / 16 != 0 || sym .flags % 4 != 2) = true

private theorem zipChanged (old new : Array ClassView.Section) (size : new.size=old.size) :
    new.zipIdx = old.zipIdx.map (fun (s,i) => ((new[i]?).getD s,i)) := by
  apply Array.ext
  · simp [size]
  · intro i hi hj
    have hn : i<new.size := by simpa using hi
    simp [hn]

structure Frame (src out : ByteArray) (v t : View) : Prop where
  size : out.size = src.size
  format : t.format = v.format
  count : t.sections.size = v.sections.size
  kinds : ∀ tab i, (tab,i) ∈ v.sections.zipIdx →
    ((t.sections[i]?).getD tab).kind = tab.kind
  tables : ∀ tab i, (tab,i) ∈ v.sections.zipIdx → isTable tab →
    t.sections[i]? = some tab ∧
    t.format.field out t.format.sectionTable (t.shBase i) .entrySize =
    v.format.field src v.format.sectionTable (v.shBase i) .entrySize ∧
    ∀ j < tab.file.len/v.format.symbol.size,
      ((symAt t out tab j .info % 16 != 1) = true ∧ (symAt v src tab j .info % 16 != 1) = true) ∨
      symAt t out tab j = symAt v src tab j ∧ ordinaryMarkerAbsent (symAt v src tab j) ∧
      (active (symAt v src tab j) →
        let k := symAt v src tab j .link
        k < 0xff00 → t.sections[k]? = v.sections[k]? ∧
        t.format.field out t.format.sectionTable (t.shBase k) .flags =
        v.format.field src v.format.sectionTable (v.shBase k) .flags)

private theorem noMarker (s : PathNameSource) (src : ByteArray) (tab : ClassView.Section)
    (h : s.view.sections[i]?=some tab) (absent : ordinaryMarkerAbsent (symAt s.view src tab j)) :
    structuredObject src s i j = false := by
  unfold structuredObject
  simp only [h,Id.run]
  change (if _ then _ else _) = _
  rw [if_pos absent]
  rfl

private theorem rows (s t : PathNameSource) (h : Frame src out s.view t.view)
    (tab : ClassView.Section) (i : Nat) (mem : (tab,i) ∈ s.view.sections.zipIdx)
    (table : isTable tab) (init : List ObjectLocation) :
    objectRowsAt (tab.kind==2) t.view out (256^s.view.format.word) false i
      (tab.file.len/s.view.format.symbol.size) (symAt t.view out tab) init (structuredObject out t i) =
    objectRowsAt (tab.kind==2) s.view src (256^s.view.format.word) false i
      (tab.file.len/s.view.format.symbol.size) (symAt s.view src tab) init (structuredObject src s i) := by
  obtain ⟨pos,_,symbols⟩ := h.tables tab i mem table
  have original : s.view.sections[i]?=some tab := by
    have m := Array.mem_zipIdx' mem
    simpa [Array.getElem?_eq_getElem m.1] using congrArg some m.2.symm
  simp only [objectRowsAt,Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  apply List.forIn'_congr rfl rfl
  intro j hj acc
  rcases symbols j (by simpa using hj) with ⟨nt,ot⟩|⟨word,absent,owner⟩
  · dsimp only
    rw [noMarker t out tab pos (by simp [ordinaryMarkerAbsent,nt]),
        noMarker s src tab original (by simp [ordinaryMarkerAbsent,ot])]
    simp only [nt,ot,Bool.true_or,Bool.false_eq_true,↓reduceIte]
  · have mn := noMarker t out tab pos (word ▸ absent)
    have mo := noMarker s src tab original absent
    dsimp only
    rw [mn,mo,word]
    by_cases act : active (symAt s.view src tab j)
    · have a := act
      simp only [active,Bool.not_eq_true'] at a
      simp only [a,Bool.false_eq_true,↓reduceIte]
      by_cases low : symAt s.view src tab j .link < 0xff00
      · have ⟨same,flag⟩ := owner act low
        simp only [same,flag]
      · simp only [Nat.le_of_not_gt low,↓reduceIte]
    · simp only [active,Bool.not_eq_true',Bool.not_eq_false] at act
      simp [act]

theorem roster (s t : PathNameSource) (h : Frame src out s.view t.view) :
    pathObjects out t = pathObjects src s ∧ structuredObjects out t = structuredObjects src s := by
  have locations : objectLocationsAt true t.view out (256^t.view.format.word) false (structuredObject out t) =
      objectLocationsAt true s.view src (256^s.view.format.word) false (structuredObject src s) := by
    simp only [objectLocationsAt,zipChanged s.view.sections t.view.sections h.count,Array.forIn_map]
    congr 1
    apply Array.forIn'_congr rfl rfl
    intro ⟨tab,i⟩ mem acc
    dsimp only
    have kind := h.kinds tab i mem
    by_cases kn : isTable tab
    · obtain ⟨pos,entry,_⟩ := h.tables tab i mem kn
      have eq := rows s t h tab i mem kn acc
      unfold symAt at eq
      simp only [h.format] at eq entry
      simp only [pos,Option.getD_some,h.size,h.format,Bool.true_and,entry,eq]
    · have k2 : tab.kind ≠ 2 := fun e => kn (.inl e)
      have k11 : tab.kind ≠ 11 := fun e => kn (.inr e)
      simp [kind,k2,k11]
  refine ⟨by simp only [pathObjects,locations],?_⟩
  simp only [structuredObjects,zipChanged s.view.sections t.view.sections h.count,Array.forIn_map]
  congr 1
  apply Array.forIn'_congr rfl rfl
  intro ⟨tab,i⟩ mem acc
  dsimp only
  have kind := h.kinds tab i mem
  rw [kind]
  split
  next kn =>
    obtain ⟨pos,_,symbols⟩ := h.tables tab i mem (by simpa using kn)
    simp only [pos,Option.getD_some,h.format,Std.Legacy.Range.forIn_eq_forIn_range']
    congr 1
    apply List.forIn'_congr rfl rfl
    intro j hj a
    dsimp only
    have m := Array.mem_zipIdx' mem
    have atOld : s.view.sections[i]? = some tab := by
      simpa [Array.getElem?_eq_getElem m.1] using congrArg some m.2.symm
    rcases symbols j (by simpa using hj) with ⟨nt,ot⟩|⟨word,absent,_⟩
    · rw [noMarker t out tab pos (by simp [ordinaryMarkerAbsent,nt]),
          noMarker s src tab atOld (by simp [ordinaryMarkerAbsent,ot])]
    · rw [noMarker t out tab pos (word ▸ absent),noMarker s src tab atOld absent]
  next => rfl

end SingleSource.DeclaredGeometry
