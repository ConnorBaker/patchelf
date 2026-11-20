import NativeBoth
import PrintedCommon
import PrintedPathIO
namespace Patchelf.Elf.ClassView.PrintPath
open StoredRunpath CommonPool

theorem pathless_of_effect (read : ReadsBoth src refs syms)
    (effect : InsertPathEffect splitObserve src dst requested) : selected refs = none := by
  obtain ⟨r,ss,s,source,_,_,linked,mapped⟩ := read
  have allRefs := (s.refs src refs).mpr ⟨linked,mapped⟩
  obtain ⟨keep,ns,srcEffect,_⟩ := effect
  have eq : refs.toList.filter selectedPath = [] := by
    simpa [splitObserve,observe,source,allRefs,bind,Except.bind,pure,Except.pure,Except.map,Except.toOption] using
      congrArg (fun o => (o.toOption.map (fun p => p.1.1)).getD []) srcEffect
  have noTag (k : Nat) (tag : k = 15 ∨ k = 29) : lastTag? refs Prod.fst k = none := by
    rw [lastTag?,Array.findRev?_eq_find?_reverse,Array.find?_eq_none]
    intro row mem found
    have n := List.filter_eq_nil_iff.mp eq row (by simpa using mem)
    rcases tag with rfl | rfl <;> simp_all [selectedPath,pathTag]
  simp [selected,noTag 15 (.inl rfl),noTag 29 (.inr rfl)]
end Patchelf.Elf.ClassView.PrintPath

namespace Patchelf.Research.NativeSetFile
open Elf CLI ClassView StoredRunpath CommonPool

theorem source_publish_print (s : Source v src text r ss i) (input : Original src)
    (records : (qualifyingRecords s).isOk = true) (resources : (nativeResources s).isOk = true)
    (dest : String) (file : System.FilePath) (w₀ w₁ : Void IO.RealWorld)
    (opened : IO.FS.readBinFile file w₀ = .ok src w₁) :
    ∃ middle out refs, setClassPath src text false none 4096 false = .ok middle ∧
      InsertPathEffect splitObserve src middle (29,text) ∧ retainRuntimeRelocations src middle = .ok () ∧
      validateBytes middle = .ok () ∧
      flagFile (request text dest) (options dest) file w₀ =
        (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
            output dest middle
            warning src middle) w₁ ∧
      ReadsBoth src refs r.names ∧ ReadsBoth middle (refs.push (29,text)) r.names ∧
      removePreferred middle = .ok out ∧ ReadsBoth out refs r.names ∧ removePreferred out = .ok out ∧
      PrintPath.read src = .ok (some {}) ∧ PrintPath.read middle = .ok (some text) ∧
      PrintPath.read out = .ok (some {}) ∧
      ∀ w₂ w₃, IO.FS.readBinFile ⟨dest⟩ w₂ = .ok middle w₃ →
        flagFile PrintedPath.request {} ⟨dest⟩ w₂ = flagLine text w₃ := by
  obtain ⟨middle,out,refs,set,effect,rel,valid,publish,original,changed,remove,removed,again⟩ :=
    source_publish_both s input records resources dest file w₀ w₁ opened
  have blank := PrintPath.pathless_of_effect original effect
  have originalLine := PrintPath.common_read original
  have changedLine := PrintPath.common_read changed
  have removedLine := PrintPath.common_read removed
  simp only [blank,PrintPath.selected_push,Option.getD_none,Option.getD_some] at originalLine changedLine removedLine
  exact ⟨middle,out,refs,set,effect,rel,valid,publish,original,changed,remove,removed,again,
    originalLine,changedLine,removedLine,fun w₂ w₃ op => PrintedPath.line _ _ _ w₂ w₃ op changedLine⟩

#print axioms source_publish_print
end Patchelf.Research.NativeSetFile
