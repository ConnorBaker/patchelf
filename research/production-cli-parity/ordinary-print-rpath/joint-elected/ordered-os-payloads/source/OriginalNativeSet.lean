import PayloadPublication
import NativeValidation
import NativeSetFile
namespace Patchelf.Research.NativeSetFile
open Elf CLI ClassView StoredRunpath

/-- Original validators and executable class gates used for the ordinary native
branch. The raw class/machine bytes also disable unrelated architecture passes. -/
structure Original (src : ByteArray) : Prop where
  wide : src[4]? = some 2
  little : src[5]? = some 1
  machine : src[18]? = some 183
  parsed : (parse src).isOk = true
  cache : (view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty = true

theorem source_write (s : Source v src text r ss i) (input : Original src)
    (records : (qualifyingRecords s).isOk = true) (resources : (nativeResources s).isOk = true)
    (dest : String) (path : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁) :
    ∃ out, setClassPath src text false none 4096 false = .ok out ∧
      InsertPathEffect splitObserve src out (29,text) ∧ retainRuntimeRelocations src out = .ok () ∧
      validateBytes out = .ok () ∧
      flagFile (request text dest) (options dest) path w₀ =
        (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
            output dest out
            warning src out) w₁ := by
  obtain ⟨out,set,effect,role,valid,_⟩ := source_validated s records resources
    (page:=4096) (keepOld:=false)
  have equation := reached text dest path src out w₀ w₁ read
    (by simp [input.wide,input.little]) input.parsed (by simp [valid,Except.isOk,Except.toBool]) input.cache set
  rw [publication text dest path src out (by simp [input.wide,input.little])
    (by simp [input.machine]) (by simp [linuxMips32,input.wide]) role (stored_payloads s records set).1] at equation
  exact ⟨out,set,effect,role,valid,equation⟩
end Patchelf.Research.NativeSetFile
#print axioms Patchelf.Research.NativeSetFile.source_write
