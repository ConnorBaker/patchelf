import Patchelf.CLI.Flags
namespace Patchelf.Research.NativeSetFile
open Elf CLI
private theorem io_pure_bind (x : α) (f : α → IO β) :
    ((pure x : IO α) >>= f) = f x := rfl
private theorem io_bind_pure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

private theorem id_pure (x : α) : (pure x : Id α) = x := rfl

private theorem id_bind (x : α) (f : α → Id β) : (x >>= f : Id β) = f x := rfl
private theorem except_pure (x : α) : (pure x : Except String α) = .ok x := rfl

def request (text : ByteArray) (dest : String) : FlagArgs :=
  {values := [("--set-rpath",.inr text),("--output",.inl dest)]}
def options (dest : String) : Options := {outputPath := some ⟨dest⟩}

/-- Internal equation adapter: pure success/guard facts are supplied by the
source theorem; this equation retains the real debug and publication actions. -/
theorem reached (text : ByteArray) (dest : String) (path : System.FilePath)
    (src out : ByteArray) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (parsed : (parse src).isOk = true)
    (valid : (validateBytes out).isOk = true)
    (cache : (ClassView.view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty = true)
    (set : ClassView.setClassPath src text false none 4096 false = .ok out) :
    flagFile (request text dest) (options dest) path w₀ =
      (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
          publishPathOrNeeded (request text dest) (options dest) path src out) w₁ := by
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read]
  simp [request,options,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.pathValue,
    List.lookup,native,set,parsed,valid,cache,
    foreignPathFlags,replaceForeignNeeded,io_pure_bind,io_bind_pure]
/-- Reached publication still performs the actual filesystem and warning actions. -/
def output (dest : String) (bytes : ByteArray) : IO Unit := do
  let path : System.FilePath := ⟨dest⟩
  let newFile := !(← path.pathExists)
  IO.FS.writeBinFile path bytes
  if newFile && !System.Platform.isWindows then
    let chmod ← IO.Process.output {cmd := "chmod",args := #["+x","--",dest]}
    if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr

def warning (src out : ByteArray) : IO Unit := do
  if src != out then
    if let some idx := keptUnnamedSymbol? src out then
      IO.eprintln s!"warning: symbol table entry refers to an unnamed section (index {idx}); section reference preserved"

def PayloadsKept (src out : ByteArray) : Prop :=
  ∃ a b, ClassView.osPathPayloads src = .ok a ∧ ClassView.osPathPayloads out = .ok b ∧ (a == b) = true

theorem except_ok_bind (x : α) (k : α → Except String β) :
    ((Except.ok x : Except String α) >>= k) = k x := rfl

theorem publication (text : ByteArray) (dest : String) (path : System.FilePath)
    (src out : ByteArray)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (notX86 : (src[18]? == some 62) = false)
    (notMips : ClassView.linuxMips32 src = false)
    (relocations : ClassView.retainRuntimeRelocations src out = .ok ()) (kept : PayloadsKept src out) :
    publishPathOrNeeded (request text dest) (options dest) path src out =
      (do output dest out; warning src out) := by
  have cls : (src[4]? == some 1) = false := by
    cases h : src[4]? == some 1 <;> simp_all
  have cn : src[4]? ≠ some 1 := by simpa using cls
  have lower : ClassView.lowerExecHeaders src out 4096 = none := by
    unfold ClassView.lowerExecHeaders
    change Option.bind (guard (src[16]? == some 2 && src[18]? == some 62)) _ = none
    have off : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by
      simp [notX86,guard]
      rfl
    rw [off]
    rfl
  have keep : ClassView.retainStartupTable src out none = .ok out := by
    simp [ClassView.retainStartupTable,bne,notX86,except_pure]
  obtain ⟨_,_,srcRead,outRead,same⟩ := kept
  simp [publishPathOrNeeded,cachePublication,native,publishPathFile,publishFlagFile,request,options,keep,srcRead,outRead,except_ok_bind,same,
    FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,
    FlagArgs.value,List.lookup,lower,
    ClassView.retainMipsRoles,notMips,ClassView.checkPathStringRoles,cn,
    relocations,IO.ofExcept,output,warning,Id.run,id_pure,id_bind,except_pure,io_pure_bind]
  rfl
#print axioms reached
#print axioms publication
end Patchelf.Research.NativeSetFile
