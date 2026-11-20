import SourceCoordinates
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Adapter
namespace FirstStage

theorem window (page : Option Nat) (src : ByteArray) (e edited : ElfFile) (r : Direct src e edited) :
    let t := syncDtStrszInFile (placed src e edited)
    let out := encodeEditWith page e edited (some src)
    ∀ a : Backed t, a.record.file.bytes out = a.bytes ∧ a.record.file.within out.size = true := by
  intro t out a
  rw [a.extent]
  refine ⟨section_window _ _ _ _ r.mask r.fits r.width r.separate _ a.i.isLt a.backed a.active,?_⟩
  have size : out.size = encodedFileSize t := by
    rw [show out = encode (placed src e edited) from direct_bytes _ _ _ _ r.mask r.fits]
    simp [encode_eq,prepLayoutForEncode,prepLayoutForEncodeWith,r.fits,encodeBody_size_eq,t]
  rw [size]
  exact decide_eq_true (section_end_le_encodedFileSize _ _ _ a.backed a.active)

theorem symbolPayload (src : ByteArray) (e edited : ElfFile) (fixed : PoolGrowth.extend? e edited = none)
    (sym : Array Symbol) (i : Nat) (original : edited.contentAt (some i) = some (.dynsym sym)) :
    let b := placed src e edited; let t := syncDtStrszInFile b
    ∀ h : i < t.sections.size, t.sections[i].writeContent = writeArray Symbol.write sym := by
  intro b t hi
  have hb : i < b.sections.size := by simpa only [t,syncDtStrszInFile_sections_size] using hi
  have original' : b.contentAt (some i) = some (.dynsym sym) := by
    simpa only [b,ElfFile.contentAt,fixedSections src e edited fixed] using original
  have raw : b.sections[i].content = .dynsym sym := by simpa [ElfFile.contentAt,hb] using original'
  have same := syncDtStrszInFile_sections_content_of_not_dynamic b i hi hb (by intro r; rw [raw]; simp)
  unfold Section.writeContent
  rw [show t.sections[i].content = .dynsym sym from same.trans raw]

theorem canonicalAbi (path : ByteArray) :
    (StringTable.mk ((nulPool.bytes ++ path).push 0)).AbiWellFormed := by
  refine ⟨(nulPool.appendPathBytes path).wf,Or.inr ?_⟩
  change (((nulPool.bytes ++ path).push 0).data[0]?) = some 0
  rw [ByteArray.data_push,ByteArray.data_append]
  change (((#[0] ++ path.data).push 0)[0]?) = some 0
  simp [Array.getElem?_append]

def zeroSym : Symbol := ⟨0,0,0,0,0,0⟩

theorem zeroEncoding : (writeArray Symbol.write #[zeroSym]).data.all (· == 0) = true := by
  simp [writeArray,Symbol.write,zeroSym,Writer.writeU8,Writer.writeU16,Writer.writeU32,Writer.writeU64]

end FirstStage
#print axioms FirstStage.window
#print axioms FirstStage.symbolPayload
#print axioms FirstStage.canonicalAbi
