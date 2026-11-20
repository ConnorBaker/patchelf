import NativeContent
namespace Patchelf.Research.NativeExtents
open Patchelf.Elf ClassView StoredNeeded Research.Soname

/-- A requested row sequence determines native decoder output up to and including
its terminating row. Later bytes and a larger physical capacity are immaterial. -/
theorem read_active (buf : ByteArray) (base limit start : Nat) (rs : List DynEntry)
    (stop : DynEntry) (terminal : stop.tag = .null) (acc : Array DynEntry)
    (space : start+rs.length < limit)
    (cells : ∀ k : Fin rs.length, Decode.decodeDynEntry buf (base+(start+k.val)*16) = rs[k.val])
    (active : ∀ r ∈ rs, r.tag ≠ .null)
    (last : Decode.decodeDynEntry buf (base+(start+rs.length)*16) = stop) :
    Decode.decodeDynamicLoop buf base limit start acc = (acc ++ rs.toArray).push stop := by
  induction rs generalizing start acc with
  | nil =>
    rw [Decode.decodeDynamicLoop]
    simp only [List.length_nil,Nat.add_zero] at space last
    simp [Layout.dynEntrySize,Nat.not_le_of_lt space,last,terminal]
  | cons x xs ih =>
    have first := cells ⟨0,by simp⟩
    simp only [Nat.add_zero,List.getElem_cons_zero] at first
    have live := active x (by simp)
    rw [Decode.decodeDynamicLoop]
    simp only [show ¬start ≥ limit by simp only [List.length_cons] at space; omega,
      ↓reduceDIte,Layout.dynEntrySize,first]
    have tail := ih (start+1) (acc.push x) (by simp only [List.length_cons] at space; omega)
      (fun k => by simpa [Nat.add_assoc,Nat.add_comm 1] using cells ⟨k.val+1,by simp⟩)
      (fun r hr => active r (List.mem_cons_of_mem _ hr))
      (by simpa [Nat.add_assoc,Nat.add_comm 1] using last)
    rw [tail]
    simp [Array.push_append]

def sourceEntry (src : ByteArray) (ws : Words) (base i : Nat) : DynEntry :=
  let off := base + i*16
  ⟨DynTag.decodeU64 (Reader.readU64 (planned src ws ⟨off,8⟩) 0),
   Reader.readU64 (planned src ws ⟨off+8,8⟩) 0⟩

def scalars (base n : Nat) := (List.range (n+1)).flatMap fun i =>
  [(⟨base+i*16,8⟩ : Span),⟨base+i*16+8,8⟩]

theorem entry_read (base n i : Nat) (hi : i ≤ n)
    (lic : Licensed src ws (cellSupport ws (scalars base n))) :
    Decode.decodeDynEntry (emit src ws) (base+i*16) = sourceEntry src ws base i := by
  have read (j : Nat) (valid : j=0 ∨ j=8) :
      Reader.readU64 (emit src ws) (base+i*16+j) =
      Reader.readU64 (planned src ws ⟨base+i*16+j,8⟩) 0 := by
    have mem : (⟨base+i*16+j,8⟩ : Span) ∈ scalars base n := List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr (by omega),by rcases valid with rfl|rfl <;> simp⟩
    obtain ⟨cell,fit⟩ := planned_read (src:=src) (ws:=ws) mem lic
    have slice := readU64_extract_eq (emit src ws) (base+i*16+j) 8 0 (by decide)
      (by simpa only [emit_size] using fit)
    exact slice.trans (congrArg (fun b => Reader.readU64 b 0) cell)
  have tag := read 0 (Or.inl rfl)
  simp only [Nat.add_zero] at tag
  simp only [Decode.decodeDynEntry,sourceEntry,tag,read 8 (Or.inr rfl),Nat.add_zero]

end Patchelf.Research.NativeExtents
