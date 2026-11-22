import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
namespace EnrolledFile
def args (pairs : List StoredNeeded.Names) (dest : String) (files : Array String) : FlagArgs :=
  {replacements := pairs, values := [("--output",.inl dest)],files}
theorem flagBytes_eq (pairs : List StoredNeeded.Names) (dest : String) (files : Array String)
    (opts : Options) (src out : ByteArray) :
    flagBytes (args pairs dest files) opts src out = .ok out := by
  let a := args pairs dest files
  change flagBytes a opts src out = _
  have has : ∀ key, a.has key = false := fun _ => rfl
  have path : ∀ key, a.pathValue key = none := by
    intro key
    simp only [a,args,FlagArgs.pathValue,List.lookup_cons]
    split <;> rfl
  have noInterp : a.bytesValue "--set-interpreter" = none := rfl
  have noSoname : a.bytesValue "--set-soname" = none := rfl
  have noEdit : a.editsSearchPath = false := rfl
  simp [flagBytes,has,path,noInterp,noSoname,noEdit]
  rfl
theorem pathBytes_eq (pairs : List StoredNeeded.Names) (dest : String) (files : Array String)
    (opts : Options) (src out : ByteArray) (arch : linuxMips32 src=false) :
    pathBytes (args pairs dest files) opts src out = .ok (out,none) := by
  let a := args pairs dest files
  change pathBytes a opts src out = _
  have ordinary : a.ordinaryPathSet=false := rfl
  have noSet : a.pathValue "--set-rpath"=none := rfl
  have imp : ordinaryI386Imports a src=none := by simp [ordinaryI386Imports,ordinaryI386Set,ordinary]
  have bytes := flagBytes_eq pairs dest files opts src out
  change flagBytes a opts src out = _ at bytes
  simp [pathBytes,ordinary,imp,publishedMipsRoles,retainMipsRoles,arch,bytes,noSet]
  rfl
end EnrolledFile
