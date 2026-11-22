import CandidateGrid
open Patchelf Elf ClassView Encoder Writer CLI MappedPathSet
namespace OriginalField
deriving instance ReflBEq, LawfulBEq for Span

theorem clipped (area : Span) (reads : List Span) (r : Span)
    (h : r∈(relativeReads area reads).eraseDups) (n : Nat) (inside : n<r.len) : r.pos+n<area.len := by
  obtain ⟨old,_,picked⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp h)
  split at picked
  · cases Option.some.inj picked
    simp only at inside ⊢
    omega
  · contradiction

/-- An original word can license the entire field at once. Additional enrolled lanes can
be supplied by the three source-derived row readings at the same proposed cut. -/
def witness (src : ByteArray) (area : Span) (rs : List Span) (keep : Array DynEntry) (j pool : Nat)
    (field : src.extract (area.pos+(j*16+8)) (area.pos+(j*16+8)+8) = writeU64 pool.toUInt64) :
    Except String (PLift (agrees src area rs keep ⟨.runpath,pool.toUInt64⟩ j=true)) :=
  if h : confined rs j then .ok ⟨frees _ _ _ _ _ _ _ h field⟩
  else if h : agrees src area rs keep ⟨.runpath,pool.toUInt64⟩ j then .ok ⟨h⟩
  else .error "source row witness does not preserve the enrolled lanes"

end OriginalField
