import Editor.Dynamic

open Editor

-- ELF64 little endian, ET_DYN, AArch64, e_phoff 64, e_phentsize 56, e_phnum 0.
private def head := Header.emit ⟨Array.replicate 64 0⟩ [
  (0,ByteArray.mk #[0x7f,69,76,70,2,1,1]),(16,ByteArray.mk #[3,0,183,0,1]),
  (32,ByteArray.mk #[64]),(52,ByteArray.mk #[64,0,56])]
example : (Header.tableSpec head true).toOption.map (fun t => (t.pos,t.stride,t.count)) =
    some (64,56,0) := by native_decide
example : (Dynamic.memorySupport head #[] #[]).map (fun s => (s.ranges.length,s.destinations.length)) =
    some (0,0) := by native_decide
