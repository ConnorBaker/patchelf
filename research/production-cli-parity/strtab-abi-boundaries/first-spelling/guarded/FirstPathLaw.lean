import Patchelf.Elf.Ops.ReplacePath
namespace Patchelf.Elf

/-- Actual typed writer computes the complete pool, including both distinguished
    NUL positions. The original source and request are the only hypotheses. -/
theorem replacePathBytes_firstPool (input : ByteArray) (t : ElfFile) (e : ValidElfFile)
    (mode : Bool) (path : ByteArray) (d : e.dynamic.isSome)
    (defs : Option (ClassView.SourceDefinitions input)) (z : e.dynstr.size = 0) :
    (replacePathBytes input t e mode path d defs).dynstr.bytes =
        (ByteArray.mk #[0] ++ path).push 0 := by
  unfold replacePathBytes
  simp only [dif_pos z]
  rfl

theorem replacePathBytes_firstIndex (input : ByteArray) (t : ElfFile) (e : ValidElfFile)
    (mode : Bool) (path : ByteArray) (d : e.dynamic.isSome)
    (defs : Option (ClassView.SourceDefinitions input)) (z : e.dynstr.size = 0) :
    (replacePathBytes input t e mode path d defs).dynamic.map
      (fun row => (row.rpath.map Fin.val,row.runpath.map Fin.val)) =
      some (if mode then (some 1,none) else (none,some 1)) := by
  let seed : StringTable := ⟨⟨#[0]⟩⟩
  let pool := seed.appendPathBytes path
  have len : pool.size = 1 + path.size + 1 := by
    simp [pool,seed,StringTable.appendPathBytes,ByteArray.size_push]
    rfl
  have rule : replacePathBytes input t e mode path d defs =
      setPathInPool e mode pool (by omega) ⟨1,by omega⟩ := by
    unfold replacePathBytes
    simp only [dif_pos z]
    rfl
  rw [rule]
  cases hd : e.dynamic with
  | none => simp [hd] at d
  | some value =>
    cases mode <;> simp [setPathInPool, DynamicSection.setRpathTag, hd]

end Patchelf.Elf
#print axioms Patchelf.Elf.replacePathBytes_firstPool
#print axioms Patchelf.Elf.replacePathBytes_firstIndex
