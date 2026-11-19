import HeaderGrowth
import PlacedSectionKinds

namespace ElfDenotation.IsolatedLoad
open Growth Growth.FormatSpec NameOnly.RuntimeCore UsefulConstruction

/-- Actual placement leaves the complete ELF64 header untouched: every generated
write belongs to a source PHT or SHT scalar, both located after the header. -/
theorem placed_header_bytes (before : DirectBoundary.Boundary src) (w : Program)
    (p : Placement src edited budget)
    (made : makePlacement src edited old width sink budget
      (offsetFields before.image w sink) = .ok p)
    (phoff : 64 ≤ before.image.header.phoff.val)
    (shoff : 64 ≤ before.image.header.shoff.val) (fits : 64 ≤ src.size)
    (i : Nat) (inside : i < 64) :
    (emit before.image.order p).byte i = src.byte i := by
  apply retained_byte p (by omega)
  intro u hu
  obtain ⟨x,hx,atByte⟩ := written_field p made hu
  rw [atByte]
  rcases field_location before.image hx with ⟨j,r,_,loc,_⟩ | ⟨j,_,loc⟩
  · omega
  · dsimp at loc
    omega

/-- SAME actual runtimeHeader succeeds after the actual placement emission. -/
theorem placed_runtimeHeader (before : DirectBoundary.Boundary src) (w : Program)
    (p : Placement src edited budget)
    (made : makePlacement src edited old width sink budget
      (offsetFields before.image w sink) = .ok p)
    (phoff : 64 ≤ before.image.header.phoff.val)
    (shoff : 64 ≤ before.image.header.shoff.val) (fits : 64 ≤ src.size) :
    runtimeHeader (emit before.image.order p) =
      .ok (before.image.order,before.image.header) := by
  apply HeaderGrowth.runtimeHeader_growth (source_row_stages before).1
  · change src.size ≤ p.sink+p.width
    have := p.placed
    omega
  · intro i inside
    exact (placed_header_bytes before w p made phoff shoff fits i inside).symm

end ElfDenotation.IsolatedLoad
