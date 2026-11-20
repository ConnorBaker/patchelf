import OriginalNativeSet
import SourceBoth

namespace Patchelf.Research.NativeSetFile
open Elf CLI ClassView StoredRunpath CommonPool

theorem source_publish_both (s : Source v src text r ss i) (input : Original src)
    (records : (qualifyingRecords s).isOk = true) (resources : (nativeResources s).isOk = true)
    (dest : String) (path : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁) :
    ∃ middle out refs, setClassPath src text false none 4096 false = .ok middle ∧
      InsertPathEffect splitObserve src middle (29,text) ∧ retainRuntimeRelocations src middle = .ok () ∧
      validateBytes middle = .ok () ∧
      flagFile (request text dest) (options dest) path w₀ =
        (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
            output dest middle
            warning src middle) w₁ ∧
      ReadsBoth src refs r.names ∧ ReadsBoth middle (refs.push (29,text)) r.names ∧
      removePreferred middle = .ok out ∧ ReadsBoth out refs r.names ∧ removePreferred out = .ok out := by
  obtain ⟨bytes,set,effect,rel,valid,published⟩ := source_write s input records resources dest path w₀ w₁ read
  obtain ⟨middle,out,refs,set',_,sourceRead,_,middleRead,_,_,remove,_,outRead,again⟩ :=
    original_both s records (page := 4096) (keepOld := false)
  cases Except.ok.inj (set.symm.trans set')
  exact ⟨bytes,out,refs,set,effect,rel,valid,published,sourceRead,middleRead,remove,outRead,again⟩

#print axioms source_publish_both
end Patchelf.Research.NativeSetFile
