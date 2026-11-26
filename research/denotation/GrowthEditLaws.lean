import GrowthEdit
import GrowthCStringLaws

namespace ElfDenotation.Growth
open ScalarDescriptionProbe

theorem Plan.patches_source (p : Plan file) (patch : WordPatch file.size)
    (member : patch ∈ p.patches) :
    ∃ word ∈ metadata file p.source p.request p.placement,
      patch.target.offset = word.target.offset ∧ patch.value = UInt64.ofNat word.value := by
  obtain ⟨word, _, same⟩ := List.mem_map.mp member
  subst patch
  exact ⟨word.val,word.property,rfl,rfl⟩

theorem Plan.patches_pairwise (p : Plan file) :
    p.patches.Pairwise (fun a b => a.target.Disjoint b.target) := by
  unfold Plan.patches
  apply List.pairwise_map.mpr
  have base := p.admitted.wordsApart
  change (metadata file p.source p.request p.placement).Pairwise RawWord.Apart at base
  rw [← List.attach_map_subtype_val (metadata file p.source p.request p.placement),
    List.pairwise_map] at base
  exact base.imp (fun apart => apart)

@[simp] theorem execute_size (file : Buffer) (p : Plan file) :
    (execute file p).size = file.size+p.suffix.length := rfl

theorem execute_grows (file : Buffer) (p : Plan file) : file.size ≤ (execute file p).size := by
  simp

theorem execute_byte_frame (file : Buffer) (p : Plan file) (i : Nat)
    (inside : i < file.size)
    (outside : ∀ word ∈ metadata file p.source p.request p.placement,
      i < word.target.offset ∨ word.target.offset+8 ≤ i) :
    (execute file p).byte i = file.byte i := by
  let grown := file.appendBytes p.suffix
  have grows : file.size ≤ grown.size := by simp [grown]
  have targetInside : i < grown.size := Nat.lt_of_lt_of_le inside grows
  have patchOutside : ∀ patch ∈ p.patches,
      i < patch.target.offset ∨ patch.target.offset+8 ≤ i := by
    intro patch member
    obtain ⟨word, wordMember, offset, _⟩ := p.patches_source patch member
    simpa [offset] using outside word wordMember
  have framed := applyPatches_byte_frame grown.bytes grows p.patches ⟨i,targetInside⟩ patchOutside
  have equal : (execute file p).byte i = grown.byte i := by
    change (if h : i < grown.size then applyPatches grown.bytes grows p.patches ⟨i,h⟩ else 0) =
      (if h : i < grown.size then grown.bytes ⟨i,h⟩ else 0)
    simp only [dite_eq_left targetInside]
    exact framed
  exact equal.trans (file.appendBytes_byte p.suffix i inside)

theorem layout_execute (file : Buffer) (p : Plan file) :
    layout.run (execute file p) = layout.run file := by
  apply layout.replay file _ p.source.layout
    (observe_layout file p.source p.observed) (execute_grows file p)
  intro i member
  exact (execute_byte_frame file p i (layout.bounded file i member)
    (p.admitted.layoutFrame i member)).symm

theorem unchangedAt_execute (file : Buffer) (p : Plan file) :
    (unchangedAt p.source.layout p.placement.loadIndex p.source.dynstrSection).run
      (execute file p) =
    (unchangedAt p.source.layout p.placement.loadIndex p.source.dynstrSection).run file := by
  let reader := unchangedAt p.source.layout p.placement.loadIndex p.source.dynstrSection
  have readable := p.admitted.valuesReadable
  change (reader.run file).value.isOk = true at readable
  cases result : (reader.run file).value with
  | error message =>
    rw [result] at readable
    cases readable
  | ok values =>
    apply reader.replay file _ values result (execute_grows file p)
    intro i member
    exact (execute_byte_frame file p i (reader.bounded file i member)
      (p.admitted.valuesFrame i member)).symm

theorem execute_suffix_byte (file : Buffer) (p : Plan file) (i : Fin p.suffix.length) :
    (execute file p).byte (file.size+i.val) = p.suffix[i.val] := by
  let grown := file.appendBytes p.suffix
  have grows : file.size ≤ grown.size := by simp [grown]
  have inside : file.size+i.val < grown.size := by
    simp only [grown, Buffer.appendBytes_size]
    omega
  have outside : ∀ patch ∈ p.patches,
      file.size+i.val < patch.target.offset ∨ patch.target.offset+8 ≤ file.size+i.val := by
    intro patch _
    exact Or.inr (Nat.le_trans patch.target.fits (by omega))
  have framed := applyPatches_byte_frame grown.bytes grows p.patches ⟨file.size+i.val,inside⟩ outside
  have equal : (execute file p).byte (file.size+i.val) = grown.byte (file.size+i.val) := by
    change (if h : file.size+i.val < grown.size then
      applyPatches grown.bytes grows p.patches ⟨file.size+i.val,h⟩ else 0) =
      (if h : file.size+i.val < grown.size then grown.bytes ⟨file.size+i.val,h⟩ else 0)
    simp only [dite_eq_left inside]
    exact framed
  exact equal.trans (file.appendBytes_byte_suffix p.suffix i)

theorem copiedPool_execute (file : Buffer) (p : Plan file) (i : Fin p.source.dynstrSize) :
    (execute file p).byte (p.placement.fileOffset file+i.val) =
      file.byte (p.source.dynstrOffset+i.val) := by
  have inside : p.placement.padding+i.val < p.suffix.length := by
    simp only [Plan.suffix, List.length_append, List.length_replicate,
      List.length_map, List.length_range, List.length_singleton]
    omega
  have actual := execute_suffix_byte file p ⟨p.placement.padding+i.val,inside⟩
  simp only [Plan.suffix, List.append_assoc] at actual
  have after : (List.replicate p.placement.padding (0 : UInt8)).length ≤
      p.placement.padding+i.val := by simp
  rw [List.getElem_append_right after] at actual
  simp only [List.length_replicate, Nat.add_sub_cancel_left] at actual
  rw [List.getElem_append_left (by simp)] at actual
  simpa [Placement.fileOffset, List.getElem_map, List.getElem_range, Nat.add_assoc] using actual

theorem requestBytes_execute (file : Buffer) (p : Plan file)
    (i : Fin (p.request.data.length+1)) :
    (execute file p).byte
      (p.placement.fileOffset file+p.source.dynstrSize+i.val) =
      nulTerminated p.request.data i := by
  have inside : p.placement.padding+p.source.dynstrSize+i.val < p.suffix.length := by
    simp only [Plan.suffix, List.length_append, List.length_replicate,
      List.length_map, List.length_range, List.length_singleton]
    omega
  have actual := execute_suffix_byte file p
    ⟨p.placement.padding+p.source.dynstrSize+i.val,inside⟩
  simp only [Plan.suffix, List.append_assoc] at actual
  have skipPadding : (List.replicate p.placement.padding (0 : UInt8)).length ≤
      p.placement.padding+p.source.dynstrSize+i.val := by simp; omega
  rw [List.getElem_append_right skipPadding] at actual
  simp only [List.length_replicate] at actual
  have paddingSub : p.placement.padding+p.source.dynstrSize+i.val-p.placement.padding =
      p.source.dynstrSize+i.val := by omega
  simp only [paddingSub] at actual
  rw [List.getElem_append_right
    (as := (List.range p.source.dynstrSize).map (fun j => file.byte (p.source.dynstrOffset+j)))
    (bs := p.request.data++[0]) (by simp)] at actual
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left] at actual
  by_cases beforeEnd : i.val < p.request.data.length
  · rw [List.getElem_append_left beforeEnd] at actual
    simpa [nulTerminated, beforeEnd, Placement.fileOffset, Nat.add_assoc] using actual
  · have endIndex : i.val = p.request.data.length := by omega
    simpa [nulTerminated, beforeEnd, endIndex, Placement.fileOffset,
      List.getElem_append_right, Nat.add_assoc] using actual

theorem freshCString_execute (file : Buffer) (p : Plan file) :
    ((cstringAt (p.placement.fileOffset file) (poolSize p.source p.request)
      p.source.dynstrSize).run (execute file p)).value = .ok p.request.data := by
  let field : Field (execute file p).size (p.request.data.length+1) :=
    ⟨p.placement.fileOffset file+p.source.dynstrSize,by
      simp only [execute_size, Placement.fileOffset, Plan.suffix, List.length_append,
        List.length_replicate, List.length_map, List.length_range, List.length_singleton]
      omega⟩
  have payload : field.getBytes (execute file p).bytes = nulTerminated p.request.data := by
    funext i
    have inside : field.offset+i.val < (execute file p).size := by
      have := field.fits
      have := i.isLt
      omega
    have actual := requestBytes_execute file p i
    change (execute file p).byte (field.offset+i.val) = _ at actual
    simpa only [Buffer.byte, dite_eq_left inside, Field.getBytes, Field.index] using actual
  have text : field.cstring (execute file p).bytes = p.request.data := by
    simp only [Field.cstring, Field.byteList, payload, nulTerminated_list]
    simpa using cstringBytes_payload_nul p.request.data [] p.request.clean
  have actual := cstringAt_field_width (execute file p) (p.placement.fileOffset file)
    (poolSize p.source p.request) p.source.dynstrSize field
    (by simp [poolSize]; omega) rfl (by simp [poolSize]; omega)
    (by rw [text]; omega)
  simpa only [text] using actual

theorem oldCString_execute (file : Buffer) (p : Plan file) (index : Nat) (text : List UInt8)
    (source : ((cstringAt p.source.dynstrOffset p.source.dynstrSize index).run file).value = .ok text) :
    ((cstringAt (p.placement.fileOffset file) (poolSize p.source p.request) index).run
      (execute file p)).value = .ok text := by
  apply cstringAt_transport file (execute file p) p.source.dynstrOffset p.source.dynstrSize
    (p.placement.fileOffset file) (poolSize p.source p.request) index text source
  · simp only [poolSize]
    omega
  · have sourceView := cstringAt_success file p.source.dynstrOffset p.source.dynstrSize index text source
    obtain ⟨_,_,inside,_,_⟩ := sourceView
    simp only [execute_size, Placement.fileOffset, poolSize, Plan.suffix,
      List.length_append, List.length_replicate, List.length_map,
      List.length_range, List.length_singleton]
    omega
  · intro i
    have sourceView := cstringAt_success file p.source.dynstrOffset p.source.dynstrSize index text source
    obtain ⟨_,_,inside,_,_⟩ := sourceView
    have actual := copiedPool_execute file p ⟨index+i.val,by have := i.isLt; omega⟩
    simpa only [Nat.add_assoc] using actual

theorem r64_field (b : Buffer) (offset : Nat) (field : Field b.size 8)
    (same : field.offset = offset) :
    ((r64 offset).run b).value = .ok ((field.read (scalar64 .little) b.bytes).toNat) := by
  have fits : (⟨offset⟩ : Span 8).Fits b := by
    change offset+8 ≤ b.size
    rw [← same]
    exact field.fits
  have fieldEq : (⟨offset⟩ : Span 8).field b fits = field := by
    cases field
    simp_all [Span.field]
  have read := GrowRead.readSpan_field (⟨offset⟩ : Span 8) b fits
  rw [fieldEq] at read
  simp only [r64, GrowRead.value_bind]
  rw [read]
  simp [GrowRead.value_pure_instance, Field.read, Bind.bind, Except.bind]

theorem patch_execute (file : Buffer) (p : Plan file) (patch : WordPatch file.size)
    (member : patch ∈ p.patches) :
    ((r64 patch.target.offset).run (execute file p)).value = .ok patch.value.toNat := by
  have read : (liftField patch.target (execute_grows file p)).read (scalar64 .little)
      (execute file p).bytes = patch.value :=
    applyPatches_read_member (file.appendBytes p.suffix).bytes
      (execute_grows file p) p.patches p.patches_pairwise patch member
  have actual := r64_field (execute file p) patch.target.offset
    (liftField patch.target (execute_grows file p)) rfl
  simpa only [read] using actual

theorem metadata_execute (file : Buffer) (p : Plan file) (word : RawWord)
    (member : word ∈ metadata file p.source p.request p.placement) :
    ((r64 word.target.offset).run (execute file p)).value = .ok word.value := by
  let attached : {w // w ∈ metadata file p.source p.request p.placement} := ⟨word,member⟩
  let patch : WordPatch file.size :=
    ⟨⟨word.target.offset,(p.admitted.wordsBound word member).1⟩,UInt64.ofNat word.value⟩
  have patchMember : patch ∈ p.patches := by
    apply List.mem_map.mpr
    exact ⟨attached,by simp,rfl⟩
  have actual := patch_execute file p patch patchMember
  have fits := (p.admitted.wordsBound word member).2
  have noWrap : word.value < UInt64.size := fits
  simpa only [patch, UInt64.toNat_ofNat_of_lt' noWrap] using actual

#print axioms layout_execute
#print axioms execute_byte_frame
#print axioms metadata_execute
#print axioms unchangedAt_execute
#print axioms copiedPool_execute
#print axioms freshCString_execute
#print axioms oldCString_execute
end ElfDenotation.Growth
