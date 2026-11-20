import Patchelf.Elf.NeededSpelling

namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded MappedRequirements

/-- Read the original object values directly from the record used by the public operation. -/
theorem elected_source (h : elect src = .ok (some role)) :
    view src = .ok role.view ∧ role.view.i386Pages src = some role.layers ∧
    objectLocations role.view src = .ok role.objects ∧
    objectValues role.view src role.layers role.objects = .ok role.objectData := by
  unfold elect at h
  simp only [Bind.bind, Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try cases h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨by assumption,by assumption,by assumption,by assumption⟩

/-- The finite source licence permits both disjoint writes and overlaps that
    demand the old byte. The actual page origin may differ from the section. -/
theorem affine_payload (old new : View) (src : ByteArray) (layers : List LoadPages)
    (obj : Span) (writes : Words) (off : Nat)
    (origin : pageOrigin layers obj = some off)
    (license : Licensed src writes [⟨off,obj.len⟩]) :
    objectPayload new (emit src writes) layers obj = objectPayload old src layers obj := by
  have inReads : (⟨off,obj.len⟩ : Span) ∈ [⟨off,obj.len⟩] := by simp
  have fit : off+obj.len ≤ src.size := (license.2 _ inReads).1
  have same := emit_read license inReads
  have runtime (v : View) (bs : ByteArray) (fits : off+obj.len ≤ bs.size) :
      v.runtimeBytes (some layers) bs obj.pos obj.len = .ok ((⟨off,obj.len⟩ : Span).bytes bs) := by
    simp [View.runtimeBytes, View.runtimeOrigin, origin, need, fits,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  have target := runtime new (emit src writes) (by simpa using fit)
  have original := runtime old src fit
  unfold objectPayload
  split <;> (try split) <;> simp only [target,original,same]

/-- Project only the initial file-backed observations of one selected object.
    Zero-filled BSS needs no retained file cells. -/
inductive ObjectSupport (src : ByteArray) (writes : Words) (layers : List LoadPages) (obj : Span) : Prop
  | affine (off : Nat) (origin : pageOrigin layers obj = some off)
      (license : Licensed src writes [⟨off,obj.len⟩])
  | zero (page : LoadPages)
      (last : layers.reverse.find? (fun p => p.fileVA.overlaps obj || p.zeroVA.overlaps obj) = some page)
      (covers : page.readable && page.zeroVA.pos ≤ obj.pos && obj.pos+obj.len ≤ page.zeroVA.pos+page.zeroVA.len)

theorem ObjectSupport.payload {writes : Words} (h : ObjectSupport src writes layers obj) (old new : View) :
    objectPayload new (emit src writes) layers obj = objectPayload old src layers obj := by
  cases h with
  | affine off org lic => exact affine_payload old new src layers obj writes off org lic
  | zero page last covers => simp [objectPayload,last,covers]

theorem objectValues_emitted (src : ByteArray) (writes : Words) (old new : View)
    (layers : List LoadPages) (objects : List ObjectLocation)
    (memory : ∀ o ∈ objects, ObjectSupport src writes layers o.memory)
    (files : ∀ o ∈ objects, ∀ s ∈ o.file, Licensed src writes [s]) :
    objectValues new (emit src writes) layers objects = objectValues old src layers objects := by
  have cell (obj : ObjectLocation) (ho : obj ∈ objects) :
      (obj.file.map (·.bytes (emit src writes)),objectPayload new (emit src writes) layers obj.memory) =
      (obj.file.map (·.bytes src),objectPayload old src layers obj.memory) := by
    have file : obj.file.map (·.bytes (emit src writes)) = obj.file.map (·.bytes src) := by
      cases eq : obj.file with
      | none => rfl
      | some s =>
        have lic :=  files obj ho s (by simp [eq])
        exact congrArg some (emit_read lic (by simp))
    rw [file,(memory obj ho).payload old new]
  clear memory files
  induction objects with
  | nil => rfl
  | cons obj rest ih =>
    have same := cell obj (by simp)
    have tail := ih (fun o ho => cell o (by simp [ho]))
    simp only [objectValues,List.mapM_cons] at tail ⊢
    obtain ⟨hf,hm⟩ := Prod.ext_iff.mp same
    dsimp only at hf hm
    rw [tail,hf,hm]

def objectProtected (src : ByteArray) (words : Words) (layers : List LoadPages) (span : Span) : Bool :=
  ((layers.reverse.find? fun p => p.fileVA.overlaps span || p.zeroVA.overlaps span).any fun p =>
      p.readable && p.zeroVA.pos ≤ span.pos && span.pos+span.len ≤ p.zeroVA.pos+p.zeroVA.len) ||
    ((pageOrigin layers span).any fun off => decide (Licensed src words [⟨off,span.len⟩]))

theorem objectProtected_sound (h : objectProtected src ws layers span = true) :
    ObjectSupport src ws layers span := by
  rcases Bool.or_eq_true_iff.mp h with zero|affine
  · obtain ⟨p,hp,cover⟩ := (Option.any_eq_true _ _).mp zero
    exact .zero p hp cover
  · obtain ⟨o,ho,license⟩ := (Option.any_eq_true _ _).mp affine
    exact .affine o ho (of_decide_eq_true license)

def spellingObjectsCovered (src : ByteArray) (role : Source) (words : Words) : Bool :=
  role.objects.all fun o => objectProtected src words role.layers o.memory &&
    o.file.all fun s => decide (Licensed src words [s])

/-- A footprint certificate transports every original object through the actual byte constructor. -/
theorem covered_data {src : ByteArray} {s : Source} {ws : Words} (covered : spellingObjectsCovered src s ws = true) (v : View) :
    objectValues v (emit src ws) s.layers s.objects = objectValues s.view src s.layers s.objects := by
  have cell := List.all_eq_true.mp covered
  exact objectValues_emitted src ws s.view v s.layers s.objects
    (fun o ho => objectProtected_sound (Bool.and_eq_true_iff.mp (cell o ho)).1)
    (fun o ho => by
      have all := (Bool.and_eq_true_iff.mp (cell o ho)).2
      intro f hf
      cases e : o.file with
      | none => simp [e] at hf
      | some a => simp [e] at hf; subst f; simpa [e] using all)

end Patchelf.Elf.NeededReplacement
