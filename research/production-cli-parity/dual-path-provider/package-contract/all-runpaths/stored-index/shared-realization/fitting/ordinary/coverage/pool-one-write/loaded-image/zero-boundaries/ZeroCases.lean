import ZeroCells
import SplitBSS
open Patchelf.Elf.ClassView LoadedFrame ZeroCells
namespace ZeroCases

theorem repairedSplit (v : View) (src : ByteArray) (small : src.size < 8192) :
    objectPayload v src split ⟨0,8192⟩ = .ok (8192,none) := by
  have cls : 8192 ≤ 256^v.format.word := by cases h : v.format.wide <;> simp [Format.word,h]
  simp [changedOnly,small,cls,show zeroFillCovers split ⟨0,8192⟩ = true by decide]

def v : View := ⟨⟨true,false⟩,3,0,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,#[],#[]⟩
private def page (readable : Bool) := loadPages 4096 fun
  | .address | .fileSize | .memorySize => 4096
  | .flags => if readable then 4 else 0
  | _ => 0
def overlay (readable : Bool) := [bss 0 12288,page readable]
def data (middle : UInt8) := ByteArray.mk #[0,middle,0]

#guard match objectPayload v (data 73) (overlay true) ⟨4095,3⟩ with
  | .ok (3,some b) => b == ByteArray.mk #[0,0,73]
  | _ => false
theorem blockedInterior :
    (zero (initialByte (overlay false) 0) && zero (initialByte (overlay false) 12287)) = true ∧
    zeroFillCovers (overlay false) ⟨0,12288⟩ = false := ⟨rfl,rfl⟩
#guard match objectPayload v (data 73) (overlay false) ⟨4095,3⟩ with
  | .error e => e == "inaccessible i386 relocation memory"
  | _ => false
theorem mixedLimit (middle : UInt8) :
    objectPayload v (data middle) (overlay true) ⟨0,8192⟩ = .error "unsupported i386 runtime extent" := by rfl

#print axioms repairedSplit
#print axioms blockedInterior
#print axioms mixedLimit
end ZeroCases
