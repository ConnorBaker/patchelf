import Patchelf.Elf.ClassPlacement
import Patchelf.Elf.ClassCacheInvalidation
import Patchelf.Elf.SourceInsertion.Frame

namespace Patchelf.Elf.ClassView.EmptyRelocation
open StoredNeeded
private local instance : LawfulBEq Span where
  eq_of_beq := by intro a b h; cases a; cases b; simpa [BEq.beq, instBEqSpan.beq] using h
  rfl := by intro a; cases a; simp [BEq.beq, instBEqSpan.beq]
def rest := [Slot.name,.kind,.flags,.address,.offset,.fileSize,.link,.alignment,.entrySize]

structure Row (f : Format) (base : Nat) (src out : ByteArray) : Prop where
  target : f.field out f.sectionTable base .info = 0
  kept : ∀ slot ∈ rest, f.field out f.sectionTable base slot = f.field src f.sectionTable base slot
  entries : (Span.mk (f.field out f.sectionTable base .offset)
    (f.field out f.sectionTable base .fileSize)).bytes out = ByteArray.empty

private abbrev covers (r s : Span) := r.pos ≤ s.pos ∧ s.pos+s.len ≤ r.pos+r.len
private theorem zero4 (f : Format) : f.read ⟨Array.replicate 4 0⟩ 0 4 = 0 := by
  cases f with | mk w b => cases w <;> cases b <;> (simp [Format.read, Format.digit, Id.run]; rfl)

def qualify (src : ByteArray) (v : View) (p : CacheErasure) (j : Nat) : Except String
    (PLift (∀ stage dyn, (v.compactionReads dyn).all (fun r => r.bytes src == r.bytes stage) = true →
      stage.size = src.size → Licensed stage p.words p.reads → Row v.format (v.shBase j) src (p.output stage))) := do
  let f := v.format
  let base := v.shBase j
  let field := fun k => f.sectionTable.locate k base
  if hk : j < v.sections.size ∧ ([4,9].contains (f.field src f.sectionTable base .kind)) = true ∧
      f.field src f.sectionTable base .fileSize = 0 then
    if hc : field .info ∈ p.cells ∧ (field .info).len = 4 then
      if hr : ∀ slot ∈ rest, covers v.sht (field slot) ∧ ∃ r ∈ p.reads, covers r (field slot) then
        if hf : v.sht.pos+v.sht.len ≤ src.size then
          return ⟨by
            intro stage dyn same size license
            letI : LawfulBEq ByteArray := byteArrayLawfulBEq
            have header := (List.all_eq_true.mp same) v.sht (by simp [View.compactionReads])
            have kept (slot) (hs : slot ∈ rest) :
                f.field (p.output stage) f.sectionTable base slot = f.field src f.sectionTable base slot := by
              obtain ⟨⟨sl,sh⟩,r,member,lo,hi⟩ := hr slot hs
              exact (r.read_congr (emit_read license member) (license.2 r member).1 emit_size f _ _ lo hi).trans
                (v.sht.read_congr (eq_of_beq header).symm hf size f _ _ sl sh)
            have hw : (field .info,⟨Array.replicate (field .info).len 0⟩) ∈ p.words :=
              List.mem_map.mpr ⟨_,hc.1,rfl⟩
            have word := emit_word license hw
            have fit := (license.1 _ hw).1
            have cell := (field .info).read_bytes (emit stage p.words) (by simpa using fit)
              f 0 (field .info).len (by omega)
            refine ⟨?_,kept,?_⟩
            · change f.read (emit stage p.words) (field .info).pos (field .info).len = 0
              rw [Nat.add_zero] at cell
              rw [← cell,word,hc.2]
              exact zero4 f
            · rw [kept .fileSize (by simp [rest]),hk.2.2]
              simp [Span.bytes]⟩
        else throw "section table outside source"
      else throw "missing independent header frame"
    else throw "no assigned target"
  else throw "expected empty relocation row"

#print axioms qualify
end Patchelf.Elf.ClassView.EmptyRelocation
