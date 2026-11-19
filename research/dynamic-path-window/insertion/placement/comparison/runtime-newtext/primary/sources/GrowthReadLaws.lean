import GrowthRead
import Strings

namespace ElfDenotation.Growth
open ScalarDescriptionProbe

namespace GrowRead
@[ext] theorem ext (left right : GrowRead α) (same : left.run = right.run) : left = right := by
  cases left
  cases right
  cases same
  rfl

instance : LawfulMonad GrowRead := by
  refine LawfulMonad.mk' GrowRead ?_ ?_ ?_
  · intro α reader
    apply ext
    funext b
    cases whole : reader.run b with
    | mk value support =>
      cases value <;> simp [Functor.map, bind, bindRun, pure, whole]
  · intro α β value next
    apply ext
    funext b
    simp [Bind.bind, Pure.pure, bind, bindRun, pure]
  · intro α β γ reader next last
    apply ext
    funext b
    cases first : (reader.run b).value with
    | error message => simp [Bind.bind, bind, bindRun, first]
    | ok item =>
      cases second : ((next item).run b).value with
      | error message => simp [Bind.bind, bind, bindRun, first, second]
      | ok result => simp [Bind.bind, bind, bindRun, first, second, List.append_assoc]

@[simp] theorem value_pure (value : α) (b : Buffer) :
    ((pure value).run b).value = .ok value := rfl

@[simp] theorem value_fail (message : String) (b : Buffer) :
    ((fail message : GrowRead α).run b).value = .error message := rfl

@[simp] theorem value_bind (reader : GrowRead α) (next : α → GrowRead β) (b : Buffer) :
    ((reader >>= next).run b).value =
      ((reader.run b).value >>= fun value => ((next value).run b).value) := by
  cases first : (reader.run b).value <;> simp [Bind.bind, bind, bindRun, first, Except.bind]

@[simp] theorem value_bind_def (reader : GrowRead α) (next : α → GrowRead β) (b : Buffer) :
    ((bind reader next).run b).value =
      ((reader.run b).value >>= fun value => ((next value).run b).value) :=
  value_bind reader next b

@[simp] theorem value_pure_instance (value : α) (b : Buffer) :
    ((Pure.pure value : GrowRead α).run b).value = .ok value := rfl

@[simp] theorem value_require (condition : Bool) (message : String) (b : Buffer) :
    ((require condition message).run b).value =
      if condition then .ok () else .error message := by
  cases condition <;> rfl

@[simp] theorem value_map (f : α → β) (reader : GrowRead α) (b : Buffer) :
    ((f <$> reader).run b).value = (reader.run b).value.map f := by
  cases result : (reader.run b).value <;>
    simp [Functor.map, bind, bindRun, pure, result, Except.map]

theorem value_bind_success (reader : GrowRead α) (next : α → GrowRead β)
    (b : Buffer) (value : β) (success : ((reader >>= next).run b).value = .ok value) :
    ∃ item, (reader.run b).value = .ok item ∧ ((next item).run b).value = .ok value := by
  rw [value_bind] at success
  cases result : (reader.run b).value with
  | error error => simp [result, Bind.bind, Except.bind] at success
  | ok item => exact ⟨item,rfl,by simpa [result, Bind.bind, Except.bind] using success⟩

theorem value_map_success (f : α → β) (reader : GrowRead α)
    (b : Buffer) (value : β) (success : ((f <$> reader).run b).value = .ok value) :
    ∃ item, (reader.run b).value = .ok item ∧ f item = value := by
  rw [value_map] at success
  cases result : (reader.run b).value with
  | error error => simp [result, Except.map] at success
  | ok item => exact ⟨item,rfl,by simpa [result, Except.map] using success⟩

theorem readSpan_update (span : Span width) (b : Buffer) (fits : span.Fits b)
    (value : Fin width → UInt8) :
    ((readSpan span).run (span.update b fits value)).value = .ok value := by
  rw [readSpan_field span _ (by simpa only [Span.Fits, Span.update_size] using fits)]
  congr 1
  exact Field.getBytes_putBytes (span.field b fits) b.bytes value

theorem readSpan_append_prefix (span : Span width) (b : Buffer) (fits : span.Fits b)
    (suffix : List UInt8) :
    (readSpan span).run (b.appendBytes suffix) = (readSpan span).run b :=
  replay_appendBytes (readSpan span) b suffix _ (readSpan_field span b fits)

theorem readSpan_append_tail (b : Buffer) (suffix : List UInt8) :
    ((readSpan (⟨b.size⟩ : Span suffix.length)).run (b.appendBytes suffix)).value =
      .ok (fun i => suffix[i.val]) := by
  rw [readSpan_field _ _ (by simp [Span.Fits])]
  congr 1
  funext i
  have inside : b.size+i.val < b.size+suffix.length := by omega
  have after : ¬b.size+i.val < b.size := by omega
  simp [Span.field, Field.getBytes, Field.index, Buffer.appendBytes, after]
end GrowRead

def liftField (field : Field n width) (grows : n ≤ m) : Field m width :=
  ⟨field.offset, Nat.le_trans field.fits grows⟩

structure WordPatch (sourceSize : Nat) where
  target : Field sourceSize 8
  value : UInt64

def applyPatches (bytes : Bytes m) (grows : n ≤ m) : List (WordPatch n) → Bytes m
  | [] => bytes
  | patch :: rest =>
    applyPatches ((liftField patch.target grows).write (scalar64 .little) bytes patch.value)
      grows rest

theorem applyPatches_byte_frame (bytes : Bytes m) (grows : n ≤ m)
    (patches : List (WordPatch n)) (i : Fin m)
    (outside : ∀ patch ∈ patches,
      i.val < patch.target.offset ∨ patch.target.offset+8 ≤ i.val) :
    applyPatches bytes grows patches i = bytes i := by
  induction patches generalizing bytes with
  | nil => rfl
  | cons patch rest ih =>
    rw [applyPatches, ih _ (fun p member => outside p (by simp [member]))]
    exact (liftField patch.target grows).write_frame (scalar64 .little) bytes patch.value i
      (outside patch (by simp))

theorem applyPatches_getBytes_frame (bytes : Bytes m) (grows : n ≤ m)
    (patches : List (WordPatch n)) (field : Field n width)
    (apart : ∀ patch ∈ patches, patch.target.Disjoint field) :
    (liftField field grows).getBytes (applyPatches bytes grows patches) =
      (liftField field grows).getBytes bytes := by
  funext i
  apply applyPatches_byte_frame
  intro patch member
  have split := apart patch member
  dsimp [Field.Disjoint] at split
  have := i.isLt
  dsimp [Field.index, liftField]
  omega

theorem applyPatches_read_frame (bytes : Bytes m) (grows : n ≤ m)
    (patches : List (WordPatch n)) (field : Field n width)
    (meaning : (Fin width → UInt8) ≃ α)
    (apart : ∀ patch ∈ patches, patch.target.Disjoint field) :
    (liftField field grows).read meaning (applyPatches bytes grows patches) =
      (liftField field grows).read meaning bytes := by
  unfold Field.read
  rw [applyPatches_getBytes_frame bytes grows patches field apart]

theorem applyPatches_getBytes_frame_target (bytes : Bytes m) (grows : n ≤ m)
    (patches : List (WordPatch n)) (field : Field m width)
    (apart : ∀ patch ∈ patches, (liftField patch.target grows).Disjoint field) :
    field.getBytes (applyPatches bytes grows patches) = field.getBytes bytes := by
  funext i
  apply applyPatches_byte_frame
  intro patch member
  have separate := apart patch member
  dsimp [Field.Disjoint, liftField] at separate
  have := i.isLt
  dsimp [Field.index]
  omega

theorem Buffer.appendBytes_byte_suffix (b : Buffer) (suffix : List UInt8)
    (i : Fin suffix.length) :
    (b.appendBytes suffix).byte (b.size+i.val) = suffix[i.val] := by
  have inside : b.size+i.val < b.size+suffix.length := by omega
  have after : ¬b.size+i.val < b.size := by omega
  simp [Buffer.byte, Buffer.appendBytes, inside, after]

/-- A freshly appended segment is a bounded view into the actual new object.
It may have arbitrary padding before it and arbitrary later contents. -/
theorem Buffer.appendBytes_segment (b : Buffer) (before payload after : List UInt8)
    (field : Field (b.appendBytes (before++payload++after)).size payload.length)
    (offset : field.offset = b.size+before.length) :
    field.getBytes (b.appendBytes (before++payload++after)).bytes =
      fun i => payload[i.val] := by
  funext i
  have inside : before.length+i.val < (before++payload++after).length := by
    simp only [List.length_append]
    omega
  have byte := b.appendBytes_byte_suffix (before++payload++after)
    ⟨before.length+i.val,inside⟩
  have fileInside : b.size+(before.length+i.val) <
      (b.appendBytes (before++payload++after)).size := by
    simp only [Buffer.appendBytes_size, List.length_append]
    omega
  rw [Buffer.byte, dite_eq_left fileInside] at byte
  change (b.appendBytes (before++payload++after)).bytes (field.index i) = _
  have index : field.index i =
      (⟨b.size+(before.length+i.val),fileInside⟩ : Fin _) := by
    apply Fin.ext
    dsimp [Field.index]
    omega
  rw [index, byte]
  simp only [List.append_assoc]
  rw [List.getElem_append_right (as := before) (bs := payload++after) (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem_append_left i.isLt

/-- Transport of the *first-NUL observation*, including a larger bound, across
different physical addresses and file extents. A byte-copy law alone is weaker. -/
theorem cstring_transport (source : Bytes n) (target : Bytes m)
    (old : Field n oldWidth) (new : Field m newWidth)
    (grows : oldWidth ≤ newWidth)
    (same : ∀ i : Fin oldWidth,
      new.getBytes target ⟨i.val,Nat.lt_of_lt_of_le i.isLt grows⟩ = old.getBytes source i)
    (terminated : (old.cstring source).length < oldWidth) :
    new.cstring target = old.cstring source := by
  have initialPrefix : old.byteList source <+: new.byteList target := by
    apply List.prefix_iff_getElem.mpr
    refine ⟨by simpa [Field.byteList] using grows, ?_⟩
    intro i bound
    simp only [Field.byteList, List.getElem_ofFn]
    exact (same ⟨i,by simpa [Field.byteList] using bound⟩).symm
  obtain ⟨suffix, listEq⟩ := initialPrefix
  unfold Field.cstring
  rw [← listEq]
  exact cstringBytes_append_of_terminated _ _
    (by simpa [Field.cstring, Field.byteList] using terminated)

theorem applyPatches_read_member (bytes : Bytes m) (grows : n ≤ m)
    (patches : List (WordPatch n))
    (disjoint : patches.Pairwise (fun p q => p.target.Disjoint q.target))
    (selected : WordPatch n) (member : selected ∈ patches) :
    (liftField selected.target grows).read (scalar64 .little)
      (applyPatches bytes grows patches) = selected.value := by
  induction patches generalizing bytes with
  | nil => cases member
  | cons patch rest ih =>
    have pairs := List.pairwise_cons.mp disjoint
    rcases List.mem_cons.mp member with same | tail
    · subst selected
      rw [applyPatches, applyPatches_read_frame]
      · exact Field.read_write _ _ _ _
      · intro other otherMember
        exact (Field.disjoint_symm _ _).mp (pairs.1 other otherMember)
    · exact ih _ pairs.2 tail

#print axioms GrowRead.readSpan_update
#print axioms GrowRead.readSpan_append_tail
#print axioms applyPatches_byte_frame
#print axioms applyPatches_read_member
#print axioms Buffer.appendBytes_segment
#print axioms cstring_transport
end ElfDenotation.Growth
