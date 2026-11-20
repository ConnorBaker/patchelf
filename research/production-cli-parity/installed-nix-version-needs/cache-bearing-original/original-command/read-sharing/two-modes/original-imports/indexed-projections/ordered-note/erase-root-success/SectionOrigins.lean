import SourceCoordinates
import ViewSectionRows
import NativeWord64
import CountMember
import OwnedErase
open Patchelf.Elf Reader ClassView StoredNeeded Patchelf.Research.TypedTables
namespace Patchelf.Elf.ResolutionCache.Phases

private theorem read16 (src : ByteArray) (off : Nat) : le64.read src off 2 = (readU16 src off).toNat := by
  simp only [Format.read,Std.Legacy.Range.forIn_eq_forIn_range']
  change ((0*256+(src[off+1]?.getD 0).toNat)*256+(src[off+0]?.getD 0).toNat) = _
  have byte (i : Nat) : src[i]?.getD 0 = readU8 src i := by by_cases h : i < src.size <;> simp [readU8,h]
  simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero,byte,readU16,UInt16.toNat_or,UInt16.toNat_shiftLeft,UInt8.toNat_toUInt16]
  have lo := (readU8 src off).toNat_lt
  have hi := (readU8 src (off+1)).toNat_lt
  change (readU8 src (off+1)).toNat * 256 + (readU8 src off).toNat = (readU8 src off).toNat ||| ((readU8 src (off+1)).toNat <<< 8) % 65536
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.or_comm,Nat.mul_comm (readU8 src (off+1)).toNat,
    ← Nat.two_pow_add_eq_or_of_lt lo]

structure SectionOrigins (a : Ready src e) where
  oldFmt : a.old.format = le64
  newFmt : a.v.format = le64
  oldCount : a.old.sections.size = e.sections.size
  newCount : a.v.sections.size = e.sections.size-1
  oldOrigin : a.old.sht.pos = a.g.sh
  newOrigin : a.v.sht.pos = a.g.sh
  inside : a.g.sh + e.sections.size * 64 ≤ src.size
  removed : a.n < e.sections.size

theorem Ready.sectionOrigins (pe : ParsedElf) (a : Ready src pe.elf) (parsed : parse src = .ok pe)
    (held : Licensed src a.x.val [⟨40,8⟩]) (oldFmt : a.old.format = le64) (newFmt : a.v.format = le64) :
    SectionOrigins a := by
  obtain ⟨atOff,bound,hn⟩ := geometrySection src pe.elf a.n a.rt a.geometryRead
  obtain ⟨_,head⟩ := parsedHeaderView src pe parsed
  have orig : le64.field src le64.header 0 .shoff = a.g.sh := by
    change le64.read src 40 8 = _
    rw [read64,atOff,decodedSh src pe parsed]
  have nr := pe.isValid.header_counts.2.1
  rw [head] at nr
  have cnt := viewTables_section_count a.source
  rw [oldFmt] at cnt
  change a.old.sections.size = le64.read src 60 2 at cnt
  have oc : a.old.sections.size = pe.elf.sections.size := by rw [cnt,read16]; exact nr
  obtain ⟨_,_,oldTab⟩ := section_header_selection a.source
  rw [oldFmt,orig] at oldTab
  obtain ⟨viewed,_,newTab⟩ := assigned_cache_sections pe a.enough a.words held a.model newFmt
  rw [orig] at newTab
  have sc := viewTables_section_count viewed
  have both := congrArg Span.len ((section_header_selection viewed).2.2.symm.trans newTab)
  rw [newFmt] at sc both
  change le64.field (emit src a.x.val) le64.header 0 .shnum*64 = (pe.elf.sections.size-1)*64 at both
  exact ⟨oldFmt,newFmt,oc,by change a.v.sections.size = _; omega,congrArg Span.pos oldTab,
    congrArg Span.pos newTab,bound,hn⟩

end Patchelf.Elf.ResolutionCache.Phases
