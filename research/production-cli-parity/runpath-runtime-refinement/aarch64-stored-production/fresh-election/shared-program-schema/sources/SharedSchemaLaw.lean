import SharedProgramCodec
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView.SharedCodec
deriving instance ReflBEq, LawfulBEq for Slot
 theorem locate_len (schema : Schema) (wanted : Slot) (a b : Nat) :
    (schema.locate wanted a).len = (schema.locate wanted b).len := by
  induction schema generalizing a b with
  | nil => rfl
  | cons entry rest ih =>
    simp only [Schema.locate]
    split
    · rfl
    · exact ih _ _
/-- The SAME field declaration constructs and interprets every occurrence.
Absent fields retain the actual reader's zero default; present values wrap. -/
 theorem schema_read (f : Format) (values : Slot → Nat) (schema : Schema)
    (widths : ∀ entry ∈ schema, entry.2=4 ∨ entry.2=8)
    (wanted : Slot) (lead tailBytes : ByteArray) :
    f.field (lead++f.encodeProgramSchema values schema++tailBytes) schema lead.size wanted =
      values wanted % 256^(schema.locate wanted 0).len := by
  induction schema generalizing lead with
  | nil => simp [Format.field,Schema.locate,Format.read,Nat.mod_one]
  | cons entry rest ih =>
    obtain ⟨label,width⟩ := entry
    have hw : width=4 ∨ width=8 := widths (label,width) (by simp)
    have hs := scalar_size f width (values label) hw
    have hr : ∀ entry ∈ rest, entry.2=4 ∨ entry.2=8 := fun e he => widths e (by simp [he])
    by_cases equal : label == wanted
    · have eq : label=wanted := eq_of_beq equal
      subst wanted
      have window := read_window f lead (f.programScalar width (values label))
        (f.encodeProgramSchema values rest++tailBytes)
      rw [hs,scalar_read f width hw] at window
      simpa [Format.field,Schema.locate,Format.encodeProgramSchema,ByteArray.append_assoc] using window
    · have prior := ih hr (lead++f.programScalar width (values label))
      simpa only [Format.field,Format.encodeProgramSchema,Schema.locate,equal,Bool.false_eq_true,
        if_false,ByteArray.append_assoc,ByteArray.size_append,hs,Nat.zero_add,
        locate_len rest wanted width 0] using prior
theorem program_read (f : Format) (values : Slot → Nat) (wanted : Slot) :
    f.field (f.encodeProgramSchema values f.program) f.program 0 wanted =
      values wanted % 256^(f.program.locate wanted 0).len := by
  have widths : ∀ entry ∈ f.program, entry.2=4 ∨ entry.2=8 := by
    rcases f with ⟨wide,msb⟩; cases wide <;> simp [Format.program,Format.word]
  simpa using schema_read f values f.program widths wanted ByteArray.empty ByteArray.empty
#print axioms schema_read
#print axioms program_read
end Patchelf.Elf.ClassView.SharedCodec
