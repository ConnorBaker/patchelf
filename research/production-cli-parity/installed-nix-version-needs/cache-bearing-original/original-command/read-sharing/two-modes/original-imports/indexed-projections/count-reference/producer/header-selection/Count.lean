import HeaderSelection
import CacheProjection
import OriginalGeometry
namespace Patchelf.Elf
open ClassView StoredNeeded Writer
abbrev le64 : Format := ⟨true,false⟩
theorem read_count (u : UInt16) : le64.read (writeU16 u) 0 2 = u.toNat := by
  simp only [Format.read, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.div_one, Format.digit, writeU16]
  rw [show List.range' 0 (2+1-1) = [0,1] by decide]
  simp
  rw [getElem?_pos _ 1 (by change 1 < 2; decide),getElem?_pos _ 0 (by change 0 < 2; decide)]
  change ((u >>> 8).toUInt8 &&& 255).toNat*256 + (u.toUInt8 &&& 255).toNat = _
  simp only [UInt8.toNat_and,UInt16.toNat_toUInt8,UInt16.toNat_shiftRight,
    show (255:Nat)=2^8-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,UInt8.reduceToNat,UInt16.reduceToNat]
  simp only [Nat.reduceMod,Nat.reducePow,Nat.mod_mod]
  have := u.toNat_lt
  omega

/-- A cache assignment list and its source projection determine the *actual* emitted
section-table span. A source byte license allows equal writes to e_shoff. -/
theorem projected_cache_sections (src : ByteArray) (ws : Words) (n : Nat)
    (enough : 64 ≤ src.size) (held : Licensed src ws [⟨40,8⟩])
    (model : ResolutionCache.Projection.table src ws = .ok v)
    (fmt : v.format = le64) (nFit : n < 65536)
    (member : (⟨60,2⟩,writeU16 n.toUInt16) ∈ ws) :
    view (emit src ws) = .ok v ∧
    le64.field (emit src ws) le64.header 0 .shentsize = 64 ∧
    v.sht = ⟨le64.field src le64.header 0 .shoff,n*64⟩ := by
  have valid : Licensed src ws [] := ⟨held.1,by simp⟩
  have hit := (ResolutionCache.Projection.view_eq enough valid).trans model
  obtain ⟨_,stride,table⟩ := section_header_selection hit
  rw [fmt] at stride table
  have off := (Span.mk 40 8).read_congr (emit_read held (by simp)) (by dsimp; omega)
    emit_size le64 40 8 (by decide) (by decide)
  have cnt := (Span.mk 60 2).read_bytes (emit src ws) (by simp; omega) le64 0 2 (by decide)
  rw [emit_word valid member,read_count] at cnt
  change n % 65536 = le64.read (emit src ws) 60 2 at cnt
  rw [Nat.mod_eq_of_lt nFit] at cnt
  refine ⟨hit,stride,table.trans ?_⟩
  change (Span.mk (le64.read (emit src ws) 40 8) (le64.read (emit src ws) 60 2*64)) = _
  rw [off,← cnt]
  rfl

end Patchelf.Elf
#print axioms Patchelf.Elf.projected_cache_sections
