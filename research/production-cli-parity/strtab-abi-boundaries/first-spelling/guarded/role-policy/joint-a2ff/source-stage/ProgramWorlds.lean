import SourceText
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder
namespace FirstStage

def plannedProgram (t : ElfFile) (i : Nat) :=
  little.field (writeArray ProgramHeader.write t.phdrs) little.program (i*Layout.phdrSize)

theorem worlds_congr (v : View) (a b : Nat → Slot → Nat) (h : ∀ i < v.segments.size, a i = b i) :
    checkedPages v a = checkedPages v b := by
  have eq : (List.range v.segments.size).map a = (List.range v.segments.size).map b :=
    List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))
  simp only [checkedPages,phtWorlds,eq]

theorem architecture (page : Option Nat) (src : ByteArray) (e edited : ElfFile)
    (r : Direct src e edited) : let b := placed src e edited; let t := syncDtStrszInFile b
    let out := encodeEditWith page e edited (some src); let v := electedView t
    little.read out 18 2 = little.read t.header.write 18 2 ∧
    checkedPages v (fun i => little.field out little.program (v.phBase i)) =
      checkedPages v (plannedProgram t) := by
  intro b t out v
  have stable := syncDtStrszInFile_eq_id t (syncDtStrszInFile_establishes_dynStrszCoherent b r.width)
  have normal : out = encode t := (direct_bytes page src e edited r.mask r.fits).trans (by change encode b = encode t; simp [encode_eq,stable,t])
  have head := extract_encode_eq_header_write t stable r.fits r.separate
  have phdr := extract_encode_eq_phdrs_writer t stable r.fits r.separate
  change (encode t).extract 0 (0+64) = t.header.write at head
  constructor
  · rw [normal,←Nat.zero_add 18,readExtract _ _ 0 64 18 2 (by decide),head]
  · apply worlds_congr
    intro i hi
    have bound : i < t.phdrs.size := by simpa [v,electedView,rows] using hi
    have within : i*Layout.phdrSize + little.program.size ≤ t.phdrs.size*Layout.phdrSize := by
      change i*56+56 ≤ t.phdrs.size*56
      omega
    funext slot
    change little.field out little.program (t.header.phoff.val+i*Layout.phdrSize) slot = _
    rw [normal,fieldExtract _ _ _ _ _ _ _ within,phdr]
    rfl
end FirstStage
#print axioms FirstStage.architecture
