from pathlib import Path
import subprocess
source = subprocess.check_output(
    ["git", "show", "4a467e7fd61ac6c7df87a3e1ff39b3d6fb9441c3:lean/Patchelf/Elf/ClassSoname.lean"],text=True)
body = source.split("def sonameAllocationSource ", 1)[1].split("end Patchelf.Elf.ClassView")[0]
print("import WordEquality\nimport Patchelf.Elf.ClassSoname\nnamespace Patchelf.Elf.ClassView.Previous")
print("def sonameAllocationSource " + body)
print("""
theorem allocation_eq (v : View) (input : ByteArray) :
    sonameAllocationSource v input = ClassView.sonameAllocationSource v input := by
  simp only [sonameAllocationSource, ClassView.sonameAllocationSource,
    ← Research.ClassWrites.stagedField_eq, Research.ClassWrites.stagedField, sectionFieldReads]
  rfl'

theorem setClassSoname_eq (input text : ByteArray) (page : Nat) (keep : Bool) (reserve : ByteArray) :
    setClassSoname input text page keep reserve = ClassView.setClassSoname input text page keep reserve := by
  simp only [setClassSoname, ClassView.setClassSoname, allocation_eq]
  rfl'

#print axioms setClassSoname_eq
end Patchelf.Elf.ClassView.Previous""")
