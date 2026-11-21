module
public import Patchelf.Elf.ClassView
@[expose] public section
namespace Patchelf.Elf.ClassView

theorem Format.read_congr_at (f : Format) (src dst : ByteArray) (srcPos dstPos width : Nat)
    (same : ∀ i < width, dst[dstPos+i]? = src[srcPos+i]?) :
    f.read dst dstPos width = f.read src srcPos width := by
  simp only [Format.read,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    Nat.sub_zero,Nat.div_one]
  congr 1
  apply List.forIn'_congr rfl rfl
  intro i member value
  have lt : i < width := by simpa using member
  have digit : f.digit width (width-1-i) < width := by
    unfold Format.digit
    cases f.msb <;> simp <;> omega
  dsimp only
  rw [same _ digit]

theorem Format.read_congr (f : Format) (src dst : ByteArray) (pos width : Nat)
    (same : ∀ i < width, dst[pos+i]? = src[pos+i]?) :
    f.read dst pos width = f.read src pos width :=
  f.read_congr_at src dst pos pos width same

theorem Span.byte_congr (s : Span) (same : s.bytes dst = s.bytes src)
    (fit : s.pos+s.len ≤ src.size) (sizes : dst.size = src.size) (i : Nat) (lt : i < s.len) :
    dst[s.pos+i]? = src[s.pos+i]? := by
  have fitDst : s.pos+s.len ≤ dst.size := by omega
  have point := (ByteArray.extract_eq_extract_iff_getElem fitDst fit).mp same
  have eq := point i lt
  rw [getElem?_pos dst (s.pos+i) (by omega),getElem?_pos src (s.pos+i) (by omega)]
  exact congrArg some eq

theorem Schema.locate_bounds (schema : Schema) (base : Nat) (slot : Slot) :
    base ≤ (schema.locate slot base).pos ∧
      (schema.locate slot base).pos+(schema.locate slot base).len ≤ base+schema.size := by
  induction schema generalizing base with
  | nil => simp [Schema.locate,Schema.size]
  | cons entry rest ih =>
    obtain ⟨label,width⟩ := entry
    simp only [Schema.locate]
    split
    · simp [Schema.size]
    · have bound := ih (base+width)
      simp only [Schema.size,List.map_cons,List.sum_cons] at *
      omega

theorem Span.read_congr (s : Span) (same : s.bytes dst = s.bytes src)
    (fit : s.pos+s.len ≤ src.size) (sizes : dst.size = src.size)
    (f : Format) (pos width : Nat) (lo : s.pos ≤ pos) (hi : pos+width ≤ s.pos+s.len) :
    f.read dst pos width = f.read src pos width := by
  apply Format.read_congr
  intro i lt
  have entry := s.byte_congr same fit sizes (pos+i-s.pos) (by omega)
  simpa only [Nat.add_sub_of_le (by omega : s.pos ≤ pos+i)] using entry

theorem Span.read_bytes (s : Span) (src : ByteArray) (fit : s.pos+s.len ≤ src.size)
    (f : Format) (pos width : Nat) (inside : pos+width ≤ s.len) :
    f.read (s.bytes src) pos width = f.read src (s.pos+pos) width := by
  apply Format.read_congr_at
  intro i hi
  have bounds : pos+i < (s.bytes src).size := by
    simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left fit]
    omega
  rw [getElem?_pos (s.bytes src) (pos+i) bounds,
    getElem?_pos src (s.pos+pos+i) (by omega)]
  apply congrArg some
  simp only [Span.bytes,ByteArray.getElem_extract]
  congr 1
  omega


theorem Schema.locate_offset (schema : Schema) (slot : Slot) (base : Nat) :
    schema.locate slot base =
      ⟨base+(schema.locate slot 0).pos,(schema.locate slot 0).len⟩ := by
  have shift (schema : Schema) (a b : Nat) : schema.locate slot (a+b) =
      ⟨a+(schema.locate slot b).pos,(schema.locate slot b).len⟩ := by
    induction schema generalizing b with
    | nil => simp [Schema.locate]
    | cons head rest ih =>
      simp only [Schema.locate]
      split
      · rfl
      · simpa only [Nat.add_assoc] using ih (b+head.2)
  simpa only [Nat.add_zero] using shift schema base 0

/-- A copied source record is read through the actual class-indexed field reader. -/
theorem Format.field_bytes (f : Format) (src : ByteArray) (schema : Schema) (base : Nat)
    (fit : base+schema.size ≤ src.size) (slot : Slot) :
    f.field ((Span.mk base schema.size).bytes src) schema 0 slot =
      f.field src schema base slot := by
  have bounds := schema.locate_bounds 0 slot
  unfold Format.field
  rw [schema.locate_offset slot base]
  exact (Span.mk base schema.size).read_bytes src fit f _ _ (by simpa using bounds.2)


end Patchelf.Elf.ClassView
