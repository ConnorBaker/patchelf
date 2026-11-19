import RoleFacts
namespace ElfDenotation.Growth
theorem cstringAt_eval (b : Buffer) (base size index : Nat) :
    ((cstringAt base size index).run b).value =
      if index < size then
        ((GrowRead.readSpan (⟨base+index⟩ : Span (size-index))).run b).value >>= fun bytes =>
          let list := (List.finRange (size-index)).map bytes
          let text := cstringBytes list
          if text.length < list.length then .ok text else .error "unterminated dynamic string"
      else .error "string reference outside DT_STRSZ" := by
  by_cases inside : index < size
  · cases read : ((GrowRead.readSpan (⟨base+index⟩ : Span (size-index))).run b).value with
    | error message =>
      simp [cstringAt, GrowRead.value_bind_def, GrowRead.value_require,
        Bind.bind, Except.bind, inside, read]
    | ok bytes =>
      by_cases term : (cstringBytes ((List.finRange (size-index)).map bytes)).length < size-index
      <;> simp [cstringAt, GrowRead.value_bind_def, GrowRead.value_require,
        GrowRead.value_pure_instance, Bind.bind, Except.bind, inside, read, term]
  · simp [cstringAt, GrowRead.value_bind_def, GrowRead.value_require,
      Bind.bind, Except.bind, inside]

theorem cstringAt_field (b : Buffer) (base size index : Nat)
    (field : Field b.size (size-index)) (offset : field.offset = base+index)
    (inside : index < size) (terminated : (field.cstring b.bytes).length < size-index) :
    ((cstringAt base size index).run b).value = .ok (field.cstring b.bytes) := by
  have fits : (⟨base+index⟩ : Span (size-index)).Fits b := by
    change base+index+(size-index) ≤ b.size
    rw [← offset]
    exact field.fits
  have fieldEq : (⟨base+index⟩ : Span (size-index)).field b fits = field := by
    cases field
    simp_all [Span.field]
  have read := GrowRead.readSpan_field (⟨base+index⟩ : Span (size-index)) b fits
  rw [fieldEq] at read
  rw [cstringAt_eval, ite_eq_left inside, read]
  simp only [Bind.bind, Except.bind, ← field.byteList_eq_finRange_map b.bytes]
  have term : (cstringBytes (field.byteList b.bytes)).length < (field.byteList b.bytes).length := by
    simpa only [Field.cstring, Field.byteList, List.length_ofFn] using terminated
  simp only [term, ↓reduceIte]
  rfl

theorem cstringAt_success (b : Buffer) (base size index : Nat) (text : List UInt8)
    (success : ((cstringAt base size index).run b).value = .ok text) :
    ∃ field : Field b.size (size-index), field.offset = base+index ∧ index < size ∧
      field.cstring b.bytes = text ∧ text.length < size-index := by
  have inside : index < size := by
    by_contra outside
    simp only [cstringAt_eval, ite_eq_right outside] at success
    cases success
  have fits : (⟨base+index⟩ : Span (size-index)).Fits b := by
    by_contra outside
    simp only [cstringAt_eval, ite_eq_left inside, GrowRead.readSpan, ite_eq_right outside,
      Bind.bind, Except.bind] at success
    cases success
  let field := (⟨base+index⟩ : Span (size-index)).field b fits
  have read : ((GrowRead.readSpan (⟨base+index⟩ : Span (size-index))).run b).value =
      .ok (field.getBytes b.bytes) := GrowRead.readSpan_field _ b fits
  have listEq := field.byteList_eq_finRange_map b.bytes
  have finished := success
  rw [cstringAt_eval, ite_eq_left inside, read] at finished
  simp only [Bind.bind, Except.bind, ← listEq] at finished
  have terminated : (field.cstring b.bytes).length < size-index := by
    by_contra outside
    have bad : ¬(cstringBytes (field.byteList b.bytes)).length <
        (field.byteList b.bytes).length := by
      simpa only [Field.cstring, Field.byteList, List.length_ofFn] using outside
    rw [ite_eq_right bad] at finished
    cases finished
  have actual := cstringAt_field b base size index field rfl inside terminated
  have textEq := Except.ok.inj (actual.symm.trans success)
  exact ⟨field,rfl,inside,textEq,by simpa [textEq] using terminated⟩
namespace LiveStringPool
theorem firstNul_decomposition (bytes : List UInt8)
    (terminated : (cstringBytes bytes).length < bytes.length) :
    ∃ tail, bytes = cstringBytes bytes ++ 0 :: tail ∧
      ∀ byte ∈ cstringBytes bytes, byte ≠ 0 := by
  induction bytes with
  | nil => simp [cstringBytes] at terminated
  | cons head rest ih =>
    by_cases zero : head = 0
    · subst head
      exact ⟨rest,by simp [cstringBytes],by simp [cstringBytes]⟩
    · have shorter : (cstringBytes rest).length < rest.length := by
        simpa [cstringBytes,zero] using terminated
      obtain ⟨tail,decomposition,clean⟩ := ih shorter
      refine ⟨tail,?_,?_⟩
      · simpa [cstringBytes,zero] using congrArg (List.cons head) decomposition
      · simpa [cstringBytes,zero] using And.intro zero clean
end LiveStringPool
namespace CStringLocalFrame
open LiveStringPool
theorem cstringAt_prefix_transport (source target : Buffer)
    (oldBase oldSize oldIndex newBase newSize newIndex : Nat) (text : List UInt8)
    (success : ((cstringAt oldBase oldSize oldIndex).run source).value = .ok text)
    (inside : newIndex < newSize) (capacity : text.length < newSize-newIndex)
    (fits : newBase+newSize ≤ target.size)
    (copied : ∀ i : Fin (text.length+1),
      target.byte (newBase+newIndex+i.val) = source.byte (oldBase+oldIndex+i.val)) :
    ((cstringAt newBase newSize newIndex).run target).value = .ok text := by
  obtain ⟨old,offset,oldInside,textEq,terminated⟩ :=
    cstringAt_success source oldBase oldSize oldIndex text success
  obtain ⟨tail,decomposition,clean⟩ := firstNul_decomposition (old.byteList source.bytes)
    (by simpa [Field.cstring,Field.byteList,← textEq] using terminated)
  change old.byteList source.bytes = old.cstring source.bytes ++ 0 :: tail at decomposition
  change ∀ byte ∈ old.cstring source.bytes, byte ≠ 0 at clean
  rw [textEq] at decomposition clean
  let fresh : Field target.size (newSize-newIndex) := ⟨newBase+newIndex,by omega⟩
  have oldPrefix : text++[0] <+: old.byteList source.bytes := by
    rw [decomposition]; exact ⟨tail,by simp⟩
  have newPrefix : text++[0] <+: fresh.byteList target.bytes := by
    apply List.prefix_iff_getElem.mpr
    refine ⟨by simp [Field.byteList]; omega,?_⟩
    intro i bound
    have before := (List.prefix_iff_getElem.mp oldPrefix).2 i bound
    have byte := copied ⟨i,by simpa using bound⟩
    have oldBound : oldBase+oldIndex+i < source.size := by
      have := old.fits
      simp only [List.length_append,List.length_singleton] at bound
      omega
    have newBound : newBase+newIndex+i < target.size := by
      simp only [List.length_append,List.length_singleton] at bound
      omega
    rw [before]
    simpa only [Field.byteList,List.getElem_ofFn,Field.getBytes,Field.index,
      fresh,offset,Buffer.byte,dite_eq_left oldBound,dite_eq_left newBound] using byte.symm
  obtain ⟨suffix,whole⟩ := newPrefix
  have textFresh : fresh.cstring target.bytes = text := by
    unfold Field.cstring
    rw [← whole]
    simpa [List.append_assoc] using cstringBytes_payload_nul text suffix clean
  rw [cstringAt_field target newBase newSize newIndex fresh rfl inside
    (by rw [textFresh]; exact capacity),textFresh]
end CStringLocalFrame
end ElfDenotation.Growth
