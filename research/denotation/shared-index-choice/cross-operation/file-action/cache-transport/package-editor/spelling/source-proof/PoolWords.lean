import Patchelf.Elf.StoredNeeded

open Patchelf Elf ClassView StoredNeeded
namespace NeededSpellingProof

/-- The enrolled support includes the first NUL even when the spelling is empty. -/
def window (pool : Span) (index : Nat) (text : ByteArray) : Span :=
  ⟨pool.pos + index, text.size + 1⟩

private theorem subwindow (src : ByteArray) (pool : Span) (i : Nat) (text : ByteArray)
    (room : i + text.size + 1 ≤ pool.len) :
    (pool.bytes src).extract i (i + text.size + 1) = (window pool i text).bytes src := by
  simp only [Span.bytes,window,ByteArray.extract_extract]
  congr 1 <;> omega

private theorem counted {pool : StringTable} (h : pool.lookup i = some text) :
    pool.bytes.extract i (i + text.size + 1) = text.push 0 := by
  obtain ⟨last,content⟩ := StringTable.lookup_window h
  obtain ⟨bound,zero⟩ := getElem?_eq_some_iff.mp last
  rw [ByteArray.extract_eq_extract_append_extract (i + text.size) (by omega) (by omega),
    content,ByteArray.extract_add_one (by omega),ByteArray.append_toByteArray_singleton]
  congr 1

/-- After a successful first-NUL lookup its terminated window exactly
    characterizes every other pool giving that same result at the same index. -/
theorem lookup_iff {a b : StringTable} (old : a.lookup i = some text) :
    b.lookup i = some text ↔
      b.bytes.extract i (i + text.size + 1) = a.bytes.extract i (i + text.size + 1) := by
  have original := counted old
  exact ⟨fun fresh => (counted fresh).trans original.symm, fun frame =>
    (StringTable.lookup_of_stored_bytes _ _ _ (frame.trans original)).trans
      ((StringTable.lookup_of_stored_bytes _ _ _ original).symm.trans old)⟩

/-- Any original first-NUL read survives when its own window is enrolled.
    Arbitrary other indices in the same physical table can change. -/
theorem retained (license : Licensed src ws reads) (pool : Span) (i : Nat)
    (old : (StringTable.mk (pool.bytes src)).lookup i = some text)
    (member : window pool i text ∈ reads) :
    (StringTable.mk (pool.bytes (emit src ws))).lookup i = some text := by
  have stop := (getElem?_eq_some_iff.mp (StringTable.lookup_window old).1).1
  change i + text.size < (pool.bytes src).size at stop
  simp only [Span.bytes,ByteArray.size_extract] at stop
  have room : i + text.size + 1 ≤ pool.len := by omega
  apply (lookup_iff old).2
  simpa only [subwindow _ _ _ _ room] using emit_read license member

/-- A licensed write supplies the positive first-NUL read through the emitted pool. -/
theorem written (license : Licensed src ws reads) (pool : Span) (i : Nat) (text : ByteArray)
    (room : i + text.size + 1 ≤ pool.len)
    (member : (window pool i text, text.push 0) ∈ ws) :
    (StringTable.mk (pool.bytes (emit src ws))).lookup i =
      some ((StringTable.findNullFrom text 0 0).getD text) := by
  apply StringTable.lookup_of_stored_bytes
  rw [subwindow _ _ _ _ room]
  exact emit_word license member

/-- One encoded index is interpreted at both of its independently supplied owners. -/
theorem decodeWritten (license : Licensed src ws reads) (f : Format) (word runtime linked : Span)
    (version : Bool) (i : Nat) (rt sh : ByteArray)
    (old : (StringTable.mk (runtime.bytes src)).lookup i = some rt)
    (keep : window runtime i rt ∈ reads) (room : i + sh.size + 1 ≤ linked.len)
    (writeName : (window linked i sh, sh.push 0) ∈ ws)
    (fits : i < 256^word.len) (writeWord : (word, encode f word.len i) ∈ ws)
    (visible : (StringTable.findNullFrom sh 0 0).getD sh = sh) :
    let dst := emit src ws
    let site : Site := ⟨version, word, ⟨runtime.bytes dst⟩, ⟨linked.bytes dst⟩⟩
    decode f site (word.bytes dst) = .ok (version, rt, sh) := by
  dsimp only
  have hrt := retained license runtime i old keep
  have hsh := written license linked i sh room writeName
  simp [decode,Site.names,emit_word license writeWord,index_encode fits,hrt,hsh,visible,
    Bind.bind,Option.bind,pure]

/-- The actual final cache-note query may reselect its sections and program roles
    using the original successful query's complete support. -/
theorem noCache (license : Licensed src ws reads)
    (original : (noRuntimeCache src.size).run src = .ok ((),ss))
    (covered : ∀ s ∈ ss, s ∈ reads) :
    (noRuntimeCache (emit src ws).size).run (emit src ws) = .ok ((),ss) := by
  rw [emit_size]
  exact (noRuntimeCache src.size).replay original (fun s hs => emit_read license (covered s hs))

end NeededSpellingProof
