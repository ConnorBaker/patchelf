import ImageTyped
open Patchelf Elf ClassView MappedPathSet.PoolSource I386Image
namespace Moved.Image
def projectedHeader (m : Moved.Image src) (short bounds : String) (diagnostic : ParseError → String) :
    E {h : ElfHeader // parseImage m.clean = .ok (CleanTyped.image m.file h) ∧
      Decode.decodeShdrs m.clean h.shoff.val h.shnum.toNat = CleanTyped.rows m.file h} := do
  let headerBytes := m.file.window ⟨0,64⟩
  let virtual := headerBytes ++ zeroBytes (m.file.size-headerBytes.size)
  let ⟨width⟩ ← demand (headerBytes.size=64 ∧ 64≤m.file.size) short
  have length : virtual.size=m.file.size := by simp only [virtual,ByteArray.size_append,zeroBytes_size];omega
  have keep : m.file.window ⟨0,64⟩=virtual.extract 0 64 := (ByteArray.extract_append_eq_left width.1.symm).symm
  match head : Parse.parseHeader virtual with
  | .error why => throw (diagnostic why)
  | .ok h =>
    let ⟨fit⟩ ← demand (CleanTyped.Fits m.file.size h) bounds
    have size : m.clean.size=m.file.size := by rw [m.fileActual];rfl
    return ⟨h,ImageTyped.interpreted m h head fit (size.trans length.symm) keep⟩
end Moved.Image
