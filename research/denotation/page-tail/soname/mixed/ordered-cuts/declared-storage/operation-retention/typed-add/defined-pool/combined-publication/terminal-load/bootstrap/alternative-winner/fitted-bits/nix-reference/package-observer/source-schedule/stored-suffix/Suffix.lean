import Patchelf.Elf.PathIndexAssignments
open Patchelf Elf ClassView StoredNeeded
namespace StoredSuffix

-- Original successful C reads include their terminator (DefinedPool.stored).
theorem stored {p : StringTable} (h : p.lookup i = some n) :
    p.bytes.extract i (i+n.size+1) = n.push 0 := by
  obtain ⟨last,content⟩ := StringTable.lookup_window h
  obtain ⟨bound,zero⟩ := getElem?_eq_some_iff.mp last
  rw [ByteArray.extract_eq_extract_append_extract (i+n.size) (by omega) (by omega),
    content,ByteArray.extract_add_one (by omega),ByteArray.append_toByteArray_singleton]
  congr 1

theorem suffix {st : StringTable} {lead name : ByteArray} (h : st.lookup old = some (lead++name)) :
    st.bytes.extract (old+lead.size) (old+lead.size+name.size+1) = name.push 0 := by
  have h' := congrArg (fun bs : ByteArray => bs.extract lead.size (lead.size+(name.push 0).size)) (stored h)
  have pushed : (lead++name).push 0 = lead ++ name.push 0 := by
    apply ByteArray.ext
    simpa only [ByteArray.data_push,ByteArray.data_append] using (Array.append_push (xs:=lead.data) (ys:=name.data) (a:=0)).symm
  have right : (lead ++ name.push 0).extract lead.size (lead.size+(name.push 0).size) = name.push 0 :=
    ByteArray.extract_append_eq_right rfl rfl
  dsimp only at h'
  rw [pushed,right] at h'
  simpa only [ByteArray.extract_extract,ByteArray.size_append,ByteArray.size_push,Nat.add_assoc,Nat.min_self] using h'

def visible (raw : ByteArray) := (StringTable.findNullFrom raw 0 0).getD raw

theorem roleWindow (s : Span) (g : Array (PathIndex × ByteArray)) (i : Nat)
    (h : ∀ pair ∈ g, match pair.1.counted with
      | some raw => pair.1.pool.bytes.extract i (i+raw.size+1) = raw.push 0
      | none => pair.1.pool.lookup i = some pair.2) :
    PathIndex.windowAccepts s g i = true := by
  letI := byteArrayLawfulBEq
  apply Array.all_eq_true.mpr
  intro j hj
  have a := h g[j] (Array.getElem_mem hj)
  generalize e : g[j] = pair at *
  rcases pair with ⟨r,n⟩
  cases c : r.counted with
  | some raw => simpa [c] using a
  | none =>
    have ok : r.pool.lookup i = some n := by simpa [c] using a
    simp [c,Site.matchesWindows_eq,Site.names,ok]

theorem after (pool : Span) (ws : Words) (h : (StringTable.mk (pool.bytes src)).lookup old = some (lead++raw))
    (license : Licensed src ws [⟨pool.pos+(old+lead.size),raw.size+1⟩]) :
    (StringTable.mk (pool.bytes (emit src ws))).lookup (old+lead.size) = some (visible raw) := by
  have bytes := suffix h
  have bound := congrArg ByteArray.size bytes
  simp only [ByteArray.size_extract,ByteArray.size_push,Span.bytes] at bound
  have room : old+lead.size+raw.size+1 ≤ pool.len := by omega
  have kept := emit_read license (List.mem_singleton_self _)
  apply StringTable.lookup_of_stored_bytes
  unfold Span.bytes at *
  rw [ByteArray.extract_extract, Nat.min_eq_left (by omega)] at bytes ⊢
  simpa only [Nat.add_assoc] using kept.trans (by simpa only [Nat.add_assoc] using bytes)

end StoredSuffix
