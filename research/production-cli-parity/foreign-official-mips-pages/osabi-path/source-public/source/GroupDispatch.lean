import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
namespace GroupDispatch

def arguments (text : ByteArray) (abi dest : String) (force : Bool) (files : Array String) : FlagArgs :=
  {flags := if force then ["--force-rpath"] else [], files,
   values := [("--set-rpath", .inr text), ("--set-os-abi", .inl abi), ("--output", .inl dest)]}

def pathArgs (text : ByteArray) (dest : String) (force : Bool) (files : Array String) : FlagArgs :=
  {flags := if force then ["--force-rpath"] else [], files,
   values := [("--set-rpath", .inr text), ("--output", .inl dest)]}

set_option maxHeartbeats 1200000 in
set_option smartUnfolding false in
theorem reached (text : ByteArray) (abi dest : String) (force : Bool) (files : Array String)
    (opts : Options) (path : System.FilePath) (src : ByteArray) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁) (elf32 : src[4]? = some 1)
    (machine : let f := ClassView.Format.mk false (src[5]? == some 2)
               f.field src f.header 0 .machine = 8) :
    flagFile (arguments text abi dest force files) opts path w₀ =
    mipsOsAbiPath (arguments text abi dest force files) (pathArgs text dest force files)
      opts path src text abi w₁ := by
  let a := arguments text abi dest force files
  let pa := pathArgs text dest force files
  have print : a.has "--print-rpath" = false := by cases force <;> rfl
  have abiV : a.value "--set-os-abi" = some abi := by cases force <;> rfl
  have pathV : a.pathValue "--set-rpath" = some text := by cases force <;> rfl
  have projection : ({a with values := a.values.filter (·.1 != "--set-os-abi"), flags := a.flags.filter (!["--print-os-abi","--print-rpath"].contains ·)} : FlagArgs) = pa := by
    cases force <;> rfl
  have plain : pa.ordinaryPathSet = true := by cases force <;> rfl
  change flagFile a opts path w₀ = mipsOsAbiPath a pa opts path src text abi w₁
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read]
  simp only [print,Bool.false_and,Bool.false_eq_true,if_false,elf32,beq_self_eq_true,
    if_true,abiV,pathV,projection,plain,Bool.true_and,machine]
  change EST.bind (mipsOsAbiPath a pa opts path src text abi) _ w₁ = _
  cases h : mipsOsAbiPath a pa opts path src text abi w₁ <;> simp only [EST.bind,h] <;> rfl

end GroupDispatch
#print axioms GroupDispatch.reached
