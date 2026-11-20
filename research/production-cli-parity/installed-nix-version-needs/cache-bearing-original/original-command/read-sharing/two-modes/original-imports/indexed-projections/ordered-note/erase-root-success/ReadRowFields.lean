import SectionOrigins
open Patchelf.Elf Reader ClassView StoredNeeded Patchelf.Research.TypedTables
namespace Patchelf.Elf.ResolutionCache.Phases

def rowSupport (v : View) (i : Nat) : Span := ⟨v.shBase i,64⟩

def rowSummary (s : ClassView.Section) := (s.kind,s.file)
def rawSummary (row : ByteArray) :=
  ((readU32 row 4).toNat,Span.mk (readU64 row 24).toNat (readU64 row 32).toNat)

set_option maxHeartbeats 700000 in
theorem readRowFields (bs : ByteArray) (v : View) (opened : view bs = .ok v) (fmt : v.format = le64)
    (i : Nat) (hi : i < v.sections.size) (fit : v.shBase i+64 ≤ bs.size) :
    let row := (rowSupport v i).bytes bs
    rowSummary v.sections[i] = rawSummary row ∧
    v.sections[i].link = (readU32 row 40).toNat ∧
    v.format.field bs v.format.sectionTable (v.shBase i) .info = (readU32 row 44).toNat := by
  intro row
  have chosen := viewTables_section_at (v := v) (hdr := bs) (size := bs.size) (p := fun f => f.field bs f.program) (s := fun f => f.field bs f.sectionTable) opened ⟨i,hi⟩
  have rd32 (k : Nat) (h : k+4 ≤ 64) : le64.read bs (v.shBase i+k) 4 = (readU32 row k).toNat := by
    have q := (rowSupport v i).read_bytes bs fit le64 k 4 h
    exact q.symm.trans (read32 row k)
  have rd64 (k : Nat) (h : k+8 ≤ 64) : le64.read bs (v.shBase i+k) 8 = (readU64 row k).toNat := by
    have q := (rowSupport v i).read_bytes bs fit le64 k 8 h
    exact q.symm.trans (read64 row k)
  change v.sections[i] = _ at chosen
  rw [chosen]
  dsimp only [rowSummary,compactSection]
  rw [fmt]
  change (le64.read bs (v.shBase i+4) 4,Span.mk (le64.read bs (v.shBase i+24) 8)
    (le64.read bs (v.shBase i+32) 8)) = _ ∧ le64.read bs (v.shBase i+40) 4 = _ ∧ le64.read bs (v.shBase i+44) 4 = _
  rw [rd32 4 (by decide),rd64 24 (by decide),rd64 32 (by decide),rd32 40 (by decide),rd32 44 (by decide)]
  exact ⟨rfl,rfl,rfl⟩
end Patchelf.Elf.ResolutionCache.Phases
