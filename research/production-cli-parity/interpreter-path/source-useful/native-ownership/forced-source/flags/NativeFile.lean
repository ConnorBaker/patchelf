import FlagPublish
import StrictSource
namespace Patchelf.Research.TinyInterpreter
open Elf CLI Elf.ClassView Research.OutputAction

private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem validNames : commandSectionNames original = .ok () := by with_unfolding_all rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 8192 in
private theorem routed (src out : ByteArray) (dest : String) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "input.elf" w = .ok src w')
    (cls : src[4]? = some 2) (data : src[5]? = some 1)
    (v : View) (viewed : view src = .ok v) (skip : v.rebindInterpreter? src newPath = .ok none)
    (input : parse src = .ok parsed) (body : (FileTrailer.split src original).body = src)
    (next : ProgramEditSource) (result : next.bytes = out)
    (acts : (flagRunActions (normalArgs dest) (normalOptions dest)).run
      ⟨ProgramEditSource.ofInput src parsed,none,none⟩ = pure ((),⟨next,none,none⟩))
    (trailer : FileTrailer.restore src original (FileTrailer.split src original) out = .ok out)
    (valid : validateBytes out = .ok ())
    (publish : publishPathFile (normalArgs dest) (normalOptions dest) "input.elf" src out = writeOutput ⟨dest⟩ out) :
    flagFile (normalArgs dest) (normalOptions dest) "input.elf" w = writeOutput ⟨dest⟩ out w' := by
  have readBind (k : ByteArray → IO Unit) : (IO.FS.readBinFile "input.elf" >>= k) w = k src w' := by
    change EST.bind (IO.FS.readBinFile _) k w = _; simp only [EST.bind,read]
  have noFlag (key : String) : (normalArgs dest).has key = false := rfl
  have noSearch : (normalArgs dest).pathValue "--set-rpath" = none := rfl
  have noAdd : (normalArgs dest).pathValue "--add-rpath" = none := rfl
  have found : (normalArgs dest).bytesValue "--set-interpreter" = some newPath := rfl
  have noDefs : (normalArgs dest).bytesValue "--remove-needed" = none := rfl
  have elf : parsed.elf = original := rfl
  rw [flagFile,readBind]
  have native : (src[4]? == some 1 || src[5]? == some 2) = false := by rw [cls,data]; rfl
  let a := normalArgs dest
  have noRemove : (a.has "--remove-rpath" && a.replacements.isEmpty && a.renames.isEmpty &&
      a.flags.all (fun k => ["--remove-rpath","--debug","--no-sort","--no-clobber-old-sections"].contains k) &&
      a.values.all (fun (k,_) => k == "--output")) = false := rfl
  rw [if_neg (Bool.eq_false_iff.mp noRemove)]
  have noSoname : (((src[4]? == some 1 || src[5]? == some 2) && (a.bytesValue "--set-soname").isSome &&
      a.renames.isEmpty && a.flags.all (fun key => ["--debug","--no-sort","--no-clobber-old-sections",
        "--force-rpath","--print-soname","--print-rpath","--print-needed","--remove-rpath"].contains key) &&
      a.values.all (fun (key,_) => ["--set-soname","--set-rpath","--set-interpreter","--add-needed","--remove-needed",
        "--output","--page-size"].contains key)) = false) := by rw [native]; rfl
  rw [if_neg (Bool.eq_false_iff.mp noSoname)]
  have noNeeded : (((src[4]? == some 1 || src[5]? == some 2) && a.renames.isEmpty &&
      a.flags.all (fun k => ["--debug","--no-sort","--no-clobber-old-sections","--remove-rpath",
        "--print-needed","--print-rpath"].contains k) &&
      a.values.all (fun (k,_) => ["--add-needed","--remove-needed","--output","--page-size"].contains k) &&
      (!a.replacements.isEmpty || (a.bytesValue "--add-needed").isSome || (a.bytesValue "--remove-needed").isSome || a.has "--remove-rpath")) = false) := by
    rw [native]; rfl
  rw [if_neg (Bool.eq_false_iff.mp noNeeded)]
  rw [found]
  rw [viewed]
  change (IO.ofExcept (v.rebindInterpreter? src newPath) >>= _) w' = _
  rw [skip]
  simp only [IO.ofExcept,leftIO]
  rw [native]
  rw [if_pos (by rfl)]
  simp only [Bool.false_and,Bool.false_or,Bool.false_eq_true,if_false,noFlag,noSearch,noAdd,noDefs,found,
    Bool.and_false,Option.isNone_some,Bool.or_false,Option.isSome_none]
  have rightType : (original.header.objType != 2 && original.header.objType != 3) = false := by decide +kernel
  simp only [input,Except.mapError,↓leftIO,elf,validNames,rightType,Bool.false_eq_true,if_false,
    body,acts,result,trailer,valid,ite_self,publish]

/-- An original typed ELF, the independent source row view and name pool are
sufficient to derive every stage of the native flag action. -/
theorem nativeFile (src : ByteArray) (dest : String) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "input.elf" w = .ok src w')
    (h : Domain src) (machine : src[18]? = some 183) (cls : src[4]? = some 2) (data : src[5]? = some 1)
    (viewed : view src = .ok baseView) (pool : src.extract 296 315 = names) :
    flagFile (normalArgs dest) (normalOptions dest) "input.elf" w = writeOutput ⟨dest⟩ output w' := by
  have next := stepped src h.owners h.retainedOctet
  apply routed src output dest w w' read cls data baseView viewed (ineligible src pool)
    h.sourceParse h.body (completed src) rfl
  · exact actionState src output (normalOptions dest) dest _ (encoded src _ rfl (force src h)) next
  · exact trailer src h
  · exact validated
  · exact published src output dest kernelRequested cls machine

theorem nativeCanonical (dest : String) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "input.elf" w = .ok canonical w') :
    flagFile (normalArgs dest) (normalOptions dest) "input.elf" w = writeOutput ⟨dest⟩ output w' :=
  nativeFile canonical dest w w' read canonicalDomain canonicalMachine canonicalClass canonicalOrder inputView canonicalNames
/-- Read both requested and retained observations on the bytes sent to the destination. -/
theorem nativeEffects (src : ByteArray) (dest : String) (w w' : Void IO.RealWorld)
    (read : IO.FS.readBinFile "input.elf" w = .ok src w')
    (h : Domain src) (machine : src[18]? = some 183) (cls : src[4]? = some 2) (data : src[5]? = some 1)
    (viewed : view src = .ok baseView) (pool : src.extract 296 315 = names) :
    flagFile (normalArgs dest) (normalOptions dest) "input.elf" w = writeOutput ⟨dest⟩ output w' ∧
    parse output = .ok moved ∧ validateBytes output = .ok () ∧
    (view output >>= (·.kernelInterpreter output)) = .ok newPath ∧
    (output.toByteSlice 291 292).toByteArray = (src.toByteSlice 291 292).toByteArray :=
  ⟨nativeFile src dest w w' read h machine cls data viewed pool,reopened,validated,kernelRequested,
    gapSlice.trans h.retainedOctet.symm⟩
#print axioms nativeEffects
#print axioms nativeFile
#print axioms nativeCanonical
end Patchelf.Research.TinyInterpreter
