import Patchelf.CLI.Flags
namespace Patchelf.CLI.DebugCapacityProof
open Elf Elf.ClassView
private local instance : ReflBEq ByteArray where rfl := by rintro ⟨xs⟩; change (xs == xs) = true; simp

def args : FlagArgs := {flags:=["--add-debug-tag"],values:=[("--output",.inl "OUT")],files:=#["INPUT"]}
def opts (dbg : Bool) : Options := {debug:=dbg,outputPath:=some "OUT"}
def write (out : ByteArray) : IO Unit := do
  let dest : System.FilePath := "OUT"
  let newFile := !(← dest.pathExists)
  IO.FS.writeBinFile dest out
  if newFile && !System.Platform.isWindows then
    let chmod ← IO.Process.output {cmd:="chmod",args:=#["+x","--",dest.toString]}
    if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr
private theorem left (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
theorem action (src out : ByteArray) (hv : view src = .ok v) (ht : view out = .ok t)
    (add : addMipsDebugTag src = .ok out) : classActions args src = pure out := by
  have clear : PathVersionPlacement.clearVersions src [] = .ok src := by
    rw [PathVersionPlacement.clearVersions,show clearSymbolVersionsBytes src [] = .ok src from rfl]
    change (if src == src then Except.ok src else _) = .ok src
    rw [if_pos (beq_self_eq_true src)]
  simp +decide [classActions,classDynamicFlags,args,FlagArgs.byteStrings,FlagArgs.bytesValue,FlagArgs.value,
    FlagArgs.has,List.lookup,hv,clear,add,ht,IO.ofExcept,left]

theorem pub (src out : ByteArray) (dbg : Bool) : publishFlagFile args (opts dbg) "INPUT" src out = write out := by
  simp +decide [publishFlagFile,write,args,opts,FlagArgs.editsSearchPath,FlagArgs.pathValue,FlagArgs.bytesValue,
    FlagArgs.has,FlagArgs.value,List.lookup,left]

theorem fileAt (src out : ByteArray) (dbg : Bool) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "INPUT" w = .ok src w') (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (mips : linuxMips32 src = true) (hv : view src = .ok v) (ht : view out = .ok t)
    (add : addMipsDebugTag src = .ok out) : flagFile args (opts dbg) "INPUT" w = write out w' := by
  have readBind (k : ByteArray → IO Unit) : (IO.FS.readBinFile "INPUT" >>= k) w = k src w' := by
    change EST.bind (IO.FS.readBinFile _) k w = _
    simp only [EST.bind,read]
  rw [flagFile,readBind]
  have act := action src out hv ht add
  have published := pub src out dbg
  simp +decide [args,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.has,
    FlagArgs.byteStrings,FlagArgs.interpreterOnly,FlagArgs.ordinaryPathSet,classFlags,List.lookup,
    foreign,mips,left] at act published ⊢
  simp only [act,left,published]
  change EST.bind (write out) _ w' = _
  cases eq : write out w' <;> simp only [EST.bind,eq] <;> rfl
#print axioms fileAt
end Patchelf.CLI.DebugCapacityProof
