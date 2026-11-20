import Patchelf.Elf.MappedRequirements
import PathIndexReadback

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace VersionWord

abbrev site (pos : Nat) (pool : StringTable) : Site := ⟨true,⟨pos+4,4⟩,pool,pool⟩

theorem word_and_requirements {src : ByteArray} {ws : Words} {pos code : Nat}
    {pool : StringTable} {name : ByteArray} {extent : Span} {req : Nat × List Auxiliary}
    (source : (requirement ⟨false,false⟩ extent (site pos pool)).run src = .ok (req,reads))
    (license : Licensed src ws reads) (chosen : (site pos pool).choose (name,name) = some code)
    (member : ((site pos pool).word,encode ⟨false,false⟩ 4 code) ∈ ws) :
    pool.lookup ((Format.mk false false).read (emit src ws) (pos+4) 4) = some name ∧
    (requirement ⟨false,false⟩ extent (site pos pool)).run (emit src ws) = .ok (req,reads) := by
  have mem : code ∈ (site pos pool).codes := List.mem_of_find?_eq_some chosen
  have fits : code < 2^32 := Nat.lt_of_lt_of_le (List.mem_range.mp mem) (Nat.min_le_right _ _)
  have decoded := PathIndexReadback.word32 license member rfl fits
  change (Format.mk false false).read (emit src ws) (pos+4) 4 = code at decoded
  obtain ⟨lookup,_⟩ : pool.lookup code = some name ∧ pool.lookup code = some name := by
    have names := Site.choose_sound chosen
    cases h : pool.lookup code <;> simp_all [Site.names,site]
  exact ⟨decoded ▸ lookup,(requirement _ _ _).replay source (fun _ h => emit_read license h)⟩

end VersionWord
