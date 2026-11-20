import SourceCoordinates
import NativeWord64
import CountMember
import AssignMember
import CompactNeed
import OwnedErase

open Patchelf.Elf Reader ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases

theorem Ready.verneedRow (pe : ParsedElf) (a : Ready src pe.elf) (parsed : parse src = .ok pe)
    (held : Licensed src a.x.val [⟨40,8⟩]) (fmt : a.v.format = le64)
    (i : Nat) (inside : i < pe.elf.sections.size) (kept : i ≠ a.n) :
    let row := src.extract (a.g.sh+i*64) (a.g.sh+(i+1)*64)
    let j := if i < a.n then i else i-1
    readU32 row 4 = 0x6ffffffe →
    (readU64 row 8 &&& 0x40 = 0 ∨ (readU32 row 44).toNat < a.n) →
    (readU32 row 40).toNat ≠ a.n →
    view (emit src a.x.val) = .ok a.v ∧
      a.v.sht = ⟨a.g.sh,(pe.elf.sections.size-1)*64⟩ ∧
      ∃ hn : a.n < pe.elf.sections.size, ∃ b,
        (Span.mk (a.v.shBase j) 64).bytes (emit src a.x.val) = b ∧
        readU32 b 44 = readU32 row 44 ∧
        (pe.elf.sections.eraseIdx a.n hn)[(readU32 b 40).toNat]? = pe.elf.sections[(readU32 row 40).toNat]? := by
  intro row j kind count link
  obtain ⟨sh,bound,hn⟩ := geometrySection src pe.elf a.n a.rt a.geometryRead
  obtain ⟨elected,_,tab⟩ := assigned_cache_sections pe a.enough a.words held a.model fmt
  have origin : le64.field src le64.header 0 .shoff = a.g.sh := by
    change le64.read src 40 8 = _
    rw [Patchelf.Research.TypedTables.read64,sh,decodedSh src pe parsed]
  rw [origin] at tab
  have pos : a.v.shBase j = a.g.sh+j*64 := by rw [View.shBase,tab,fmt]; rfl
  have len : row.size = 64 := by simp only [row,ByteArray.size_extract]; omega
  have positive := Nat.zero_lt_of_ne_zero a.nonzero
  obtain ⟨b,ok,sz,_,_⟩ := compactRow_verneed pe.elf src row a.n (a.g.sh+j*64)
    (by omega) kind ((countCoherent_iff pe.elf row a.n positive hn).mpr count) link
  obtain ⟨c,eq,info,refer⟩ := compactRow_verneed_referent pe.elf src row a.n (a.g.sh+j*64)
    (by omega) kind positive hn count link
  rw [ok] at eq
  cases eq
  have fits : a.g.sh+j*64+b.size ≤ src.size := by dsimp [j]; split <;> omega
  have member := assignments_member src pe.elf a.n a.g a.x i true b inside kept ok fits a.words
  have bytes := emit_word a.valid member
  rw [sz,len] at bytes
  exact ⟨elected,tab,hn,b,pos ▸ bytes,info,refer⟩

end Patchelf.Elf.ResolutionCache.Phases
#print axioms Patchelf.Elf.ResolutionCache.Phases.Ready.verneedRow
