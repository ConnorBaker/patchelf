import RemovalInput
namespace Patchelf.Research.GeneralRemoval
open Elf CLI
private theorem io_bind_pure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

private theorem id_pure (x : α) : (pure x : Id α) = x := rfl

private theorem except_pure (x : α) : (pure x : Except String α) = .ok x := rfl

def output (dest : String) (bytes : ByteArray) : IO Unit := do
  let path : System.FilePath := ⟨dest⟩
  let newFile := !(← path.pathExists)
  IO.FS.writeBinFile path bytes
  if newFile && !System.Platform.isWindows then
    let chmod ← IO.Process.output {cmd := "chmod",args := #["+x","--",dest]}
    if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr

def PayloadsKept (src out : ByteArray) : Prop :=
  ∃ a b, ClassView.osPathPayloads src = .ok a ∧ ClassView.osPathPayloads out = .ok b ∧ (a == b) = true

theorem except_ok_bind (x : α) (k : α → Except String β) :
    ((Except.ok x : Except String α) >>= k) = k x := rfl

theorem remove_publication (dest : String) (path : System.FilePath) (src out : ByteArray)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (notX86 : (src[18]? == some 62) = false) (notMips : ClassView.linuxMips32 src = false)
    (kept : PayloadsKept src out) :
    publishPathFile (request dest) (opts dest) path src out = output dest out := by
  have cn : src[4]? ≠ some 1 := by
    have cls : (src[4]? == some 1) = false := by cases h : src[4]? == some 1 <;> simp_all
    simpa using cls
  have keep : ClassView.retainStartupTable src out none = .ok out := by
    simp [ClassView.retainStartupTable,bne,notX86,except_pure]
  obtain ⟨_,_,srcRead,outRead,same⟩ := kept
  simp [publishPathFile,publishFlagFile,request,opts,keep,srcRead,outRead,except_ok_bind,same,
    FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,
    FlagArgs.value,List.lookup,ClassView.retainMipsRoles,notMips,ClassView.checkPathStringRoles,cn,
    IO.ofExcept,output,Id.run,id_pure,except_pure,pb]
  exact io_bind_pure _


#print axioms remove_publication
end Patchelf.Research.GeneralRemoval
