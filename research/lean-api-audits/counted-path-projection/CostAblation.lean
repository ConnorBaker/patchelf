import CountedPath

namespace Patchelf.Elf.CountedPath
open StringTable

private theorem noNull_visible (raw : ByteArray) (clean : NoNullBytes raw) :
    InterpSection.visible raw = raw := by
  let rec search (i : Nat) : findNullFrom raw 0 i = none := by
    rw [findNullFrom.eq_def]
    split
    · rename_i hi
      rw [if_neg (show raw[i] ≠ 0 from clean ⟨i, hi⟩)]
      exact search (i+1)
    · rfl
  termination_by raw.size - i
  simp [InterpSection.visible,search]

/-- Matched statement of the existing StringTable.append_lookup. -/
theorem append_lookup (st : StringTable) (s : String) (clean : NoNullBytes s.toUTF8) :
    (st.append s).1.lookup (st.append s).2 = some s.toUTF8 := by
  rw [← noNull_visible _ clean]
  apply lookup_stored
  change ((st.bytes ++ s.toUTF8) ++ (⟨#[0]⟩ : ByteArray)).extract st.bytes.size
    (st.bytes.size + s.toUTF8.size + 1) = s.toUTF8.push 0
  rw [ByteArray.append_assoc]
  have size : (s.toUTF8 ++ (⟨#[0]⟩ : ByteArray)).size = s.toUTF8.size + 1 :=
    ByteArray.size_append
  rw [show st.bytes.size+s.toUTF8.size+1 = st.bytes.size+(s.toUTF8 ++ (⟨#[0]⟩ : ByteArray)).size by omega,
    ByteArray.extract_append_eq_right rfl rfl]
  apply ByteArray.ext
  rw [ByteArray.data_append]
  rfl
end Patchelf.Elf.CountedPath
