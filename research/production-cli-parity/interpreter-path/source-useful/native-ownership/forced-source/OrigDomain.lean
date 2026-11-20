import Origin
namespace Patchelf.Research.TinyInterpreter
open Elf CLI
private theorem subwindow (b : ByteArray) (len : b.size = 512)
    (w : b.extract 288 292 = "./i".toUTF8.push 0) :
    (b.toByteSlice 291 292).toByteArray = ⟨#[0]⟩ := by
  have sub := congrArg (fun (v : ByteArray) => v.extract 3 4) w
  change (b.extract 288 292).extract 3 4 = _ at sub
  rw [ByteArray.extract_extract] at sub
  have h : 292 ≤ b.size := by omega
  simpa [ByteArray.toByteSlice,h,ByteSlice.toByteArray,ByteSlice.size,ByteSlice.start,
    ByteSlice.stop,ByteSlice.byteArray] using sub

set_option maxRecDepth 8192 in
theorem conflictingAt (b : ByteArray) (len : b.size = 512)
    (z : (b.toByteSlice 291 292).toByteArray = ⟨#[0]⟩) :
    (watched b).conflicts 288 (newPath.push 0) = true := by
  have h : 292 ≤ b.size := by omega
  have s : ((b.toByteSlice 291 292).slice 0 1).toByteArray = (b.toByteSlice 291 292).toByteArray := by
    simp [ByteSlice.slice,ByteArray.toByteSlice,h,ByteSlice.size,ByteSlice.start,ByteSlice.stop,ByteSlice.byteArray]
  change (true && true && (!( ((newPath.push 0).toByteSlice 3 4).toByteArray == ((b.toByteSlice 291 292).slice 0 1).toByteArray))) = true
  rw [s,z]
  rfl

theorem originalOctet : (canonical.toByteSlice 291 292).toByteArray = ⟨#[0]⟩ := subwindow canonical originalSize originalWindow
end Patchelf.Research.TinyInterpreter
