import SpellingRows
open Patchelf Elf ClassView StoredNeeded
namespace SharedFirstNul

private theorem counted {st : StringTable} (h : st.lookup i = some text) :
    st.bytes.extract i (i+text.size+1) = text.push 0 := by
  obtain ⟨last,content⟩ := StringTable.lookup_window h
  obtain ⟨bound,zero⟩ := getElem?_eq_some_iff.mp last
  rw [ByteArray.extract_eq_extract_append_extract (i+text.size) (by omega) (by omega),
    content,ByteArray.extract_add_one (by omega),ByteArray.append_toByteArray_singleton]
  congr 1

/-- The finite original-byte and assignment check accepts every successful
    first-NUL lookup, even when several writes supply portions of its window. -/
theorem complete (h : (StringTable.mk (pool.bytes (emit src ws))).lookup i = some name) :
    SpellingRoles.readAt src ws pool i name = .ok ⟨h⟩ := by
  let dst := emit src ws
  have bound := (getElem?_eq_some_iff.mp (StringTable.lookup_window h).1).1
  change i + name.size < (pool.bytes dst).size at bound
  simp only [Span.bytes,ByteArray.size_extract] at bound
  have room : i+name.size+1 ≤ pool.len := by omega
  have bytes := counted h
  have visible := (StringTable.lookup_of_stored_bytes _ _ _ bytes).symm.trans h
  have pos : PoolIndex.window src ws ⟨pool.pos+i,name.size+1⟩ = name.push 0 := by
    rw [PoolIndex.window_image]
    change ((emit src ws).extract (pool.pos+i) (pool.pos+i+(name.size+1))) = _
    have inside : pool.pos + (i + (name.size+1)) ≤ pool.pos + pool.len := by omega
    simpa only [Span.bytes,ByteArray.extract_extract,Nat.add_assoc,Nat.min_eq_left inside] using bytes
  simp only [SpellingRoles.readAt,SpellingRoles.insist,room,pos,Option.some.inj visible,
    ↓reduceDIte,bind,Except.bind,pure,Except.pure]

theorem exact_read :
    (SpellingRoles.readAt src ws pool i name).isOk ↔
    (StringTable.mk (pool.bytes (emit src ws))).lookup i = some name := by
  constructor
  · cases res : SpellingRoles.readAt src ws pool i name with
    | error _ => intro h; cases h
    | ok witness => exact fun _ => witness.down
  · intro h
    rw [complete h]; rfl

end SharedFirstNul
