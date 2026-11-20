import FlagActionsProof
import OwnInterpreter
import ForeignOutput
namespace Patchelf.Research.TinyInterpreter
open Elf CLI Elf.ClassView Research.OutputAction

private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem self (raw : ByteArray) : (raw == raw) = true := by
  cases raw with | mk a => exact beq_self_eq_true a

theorem published (src out : ByteArray) (dest : String)
    (kern : (view out >>= (·.kernelInterpreter out)) = .ok newPath)
    (native : src[4]? = some 2) (machine : src[18]? = some 183) :
    publishPathFile (normalArgs dest) (normalOptions dest) "input.elf" src out =
      writeOutput ⟨dest⟩ out := by
  cases target : view out with
  | error e => rw [target] at kern; cases kern
  | ok v =>
    have found : v.kernelInterpreter out = .ok newPath := by
      change (view out >>= _) = _ at kern; rw [target] at kern; exact kern
    have positive : newPath.isEmpty = false := by decide
    have visible : InterpSection.visible newPath = newPath := by with_unfolding_all rfl
    have write : publishFlagFile (normalArgs dest) (normalOptions dest) "input.elf" src out =
        writeOutput ⟨dest⟩ out := by
      have startup := nativeStartup src out (some 16) machine
      simp [publishFlagFile, startup,normalArgs,normalOptions,FlagArgs.editsSearchPath,FlagArgs.pathValue,
        FlagArgs.has,FlagArgs.value,FlagArgs.bytesValue,List.lookup,positive,target,found,visible,
        IO.ofExcept,leftIO,self,writeOutput]
    have mips : linuxMips32 src = false := by simp [linuxMips32,native]
    have retain (action : Option (Array (Nat × ByteArray) → Array (Nat × ByteArray))) :
        retainMipsRoles src out action = .ok () := by simp [retainMipsRoles,mips]; rfl
    simp [publishPathFile,normalArgs,FlagArgs.pathValue,FlagArgs.has,FlagArgs.bytesValue,List.lookup,
      retain,IO.ofExcept,leftIO] at write ⊢
    rw [write]
    funext world
    change EST.bind (writeOutput _ out) _ world = _
    unfold EST.bind
    cases eq : writeOutput ⟨dest⟩ out world <;> rfl
#print axioms published
end Patchelf.Research.TinyInterpreter
