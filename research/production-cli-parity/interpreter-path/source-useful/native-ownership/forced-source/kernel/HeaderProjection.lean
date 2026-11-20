import Fields
namespace Patchelf.Elf.ClassView
open DormantFrame
private theorem reheader (a b : ByteArray) (size : Nat) (p s : Format → Nat → Slot → Nat) (f : Format)
    (fa : identify a = .ok f) (fb : identify b = .ok f)
    (bounds : (f.header.size ≤ a.size) = (f.header.size ≤ b.size))
    (fields : ∀ slot, f.field a f.header 0 slot = f.field b f.header 0 slot) :
    viewTables a size p s = viewTables b size p s := by
  simp only [viewTables,fa,fb,Bind.bind,Except.bind,fields,bounds]
theorem viewHeader (b h : ByteArray) (len : Nat) (f : Format) (p s : Format → Nat → Slot → Nat)
    (size : b.size = len) (bytes : b.extract 0 64 = h) (format : identify h = .ok f)
    (span : f.header.size ≤ 64) (large : 64 ≤ len) :
    viewTables b len p s = viewTables h len p s := by
  have cut : h.extract 0 16 = b.extract 0 16 := by rw [←bytes,ByteArray.extract_extract]; rfl
  have id : identify b = .ok f := by rw [←identify_prefix b,←cut,identify_prefix,format]
  apply reheader _ _ _ _ _ _ id format
  · have hs : h.size = 64 := by rw [←bytes,ByteArray.size_extract,size]; omega
    simp [size,hs,Nat.le_trans span large,span]
  · intro slot
    have eq := fieldExtract f b f.header 0 64 0 slot (by omega)
    simpa only [Nat.zero_add,bytes] using eq
#print axioms viewHeader
end Patchelf.Elf.ClassView
