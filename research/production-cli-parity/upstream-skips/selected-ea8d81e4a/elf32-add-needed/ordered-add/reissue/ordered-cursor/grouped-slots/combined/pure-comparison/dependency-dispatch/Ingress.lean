import Patchelf.CLI.Flags
open Patchelf Elf CLI
namespace DependencyIngress
def Keys (a : FlagArgs) : Prop :=
  a.values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k)=true
def Requested (a : FlagArgs) : Prop :=
  (!a.replacements.isEmpty || (a.bytesValue "--add-needed").isSome ||
    (a.bytesValue "--remove-needed").isSome || a.has "--remove-rpath")=true

private theorem left (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl

set_option smartUnfolding false
set_option linter.unusedSimpArgs false
theorem entered (a : FlagArgs) (opts : Options) (path : System.FilePath) (src : ByteArray)
    (io next : Void IO.RealWorld) (read : IO.FS.readBinFile path io=.ok src next)
    (elf32 : (src[4]? == some 1)=true) (flags : a.flags=[]) (ren : a.renames.isEmpty=true)
    (abi : a.value "--set-os-abi"=none) (so : a.bytesValue "--set-soname"=none)
    (ordinary : ordinaryI386Set a src=false) (ks : Keys a) (requested : Requested a) :
    flagFile a opts path io = dependencyFile a opts path src next := by
  have noFlag (k : String) : a.has k = false := by simp [FlagArgs.has,flags]
  unfold Keys at ks
  unfold Requested at requested
  rw [noFlag "--remove-rpath"] at requested
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ io = _
  simp only [EST.bind,read,elf32,Bool.true_or,abi,ordinary,noFlag,Bool.false_and,Bool.and_false,
    Bool.false_eq_true,ite_false,ite_true,so,Option.isSome_none,Bool.not_true,Bool.not_false,
    Bool.true_and,Bool.and_true,left,ren,ks,requested,flags,List.all_nil]
  change EST.bind (dependencyFile a opts path src) pure next = _
  cases h : dependencyFile a opts path src next <;> simp only [EST.bind,h] <;> rfl
end DependencyIngress
#print axioms DependencyIngress.entered
