import NativeElectedFlags
import PrintedPublication
namespace Patchelf.Research.NativeSetFile.Elected
open Elf CLI ClassView StoredRunpath CommonPool

structure SourceFile (src : ByteArray) : Prop where
  wide : src[4]? = some 2
  little : src[5]? = some 1
  machine : src[18]? = some 183
  cache : (view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty = true

/-- An ordinary command after the OS returns these bytes from the named file. -/
def afterRead (file : System.FilePath) (bytes : ByteArray) (command expected : IO Unit) : Prop :=
  ∀ w₀ w₁, IO.FS.readBinFile file w₀ = .ok bytes w₁ → command w₀ = expected w₁

structure SetPrint (src text middle : ByteArray) (r : Read) (refs : Array (Nat × ByteArray)) : Prop where
  set : setClassPath src text false none 4096 false = .ok middle
  effect : InsertPathEffect splitObserve src middle (29,text)
  relocations : retainRuntimeRelocations src middle = .ok ()
  osPayloads : PayloadsKept src middle ∧ PayloadsKept middle src
  validity : validateBytesAtPools middle r.head.dyn.link r.sym.link = .ok ()
  sourceRefs : ReadsBoth src refs r.names
  addedRefs : ReadsBoth middle (refs.push (29,text)) r.names
  sourceLine : PrintPath.read src = .ok (some {})
  setIO : ∀ dest file, afterRead file src (flagFile (request text dest) (options dest) file)
    (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"; output dest middle; warning src middle)
  printIO : ∀ file, afterRead file middle (flagFile PrintedPath.request {} file) (flagLine text)

theorem source_set_print (s : Source v src text r ss i) (input : SourceFile src)
    (records : (qualifyingRecords s).isOk = true) (resources : (electedResources s).isOk = true)
    (originalValid : (validateBytesAtPools src r.head.dyn.link r.sym.link).isOk = true) :
    ∃ middle refs, SetPrint src text middle r refs := by
  obtain ⟨middle,_,refs,set,_,before,_,after,effect,rel,_⟩ :=
    original_both (page:=4096) (keepOld:=false) s records
  obtain ⟨bytes,produced,valid⟩ := elected_validated (page:=4096) (keepOld:=false) s resources
  cases Except.ok.inj (produced.symm.trans set)
  have native : (src[4]? == some 1 || src[5]? == some 2) = false := by simp [input.wide,input.little]
  have admitted := valid_inserted s set originalValid (by simp [valid,Except.isOk,Except.toBool])
  have blank := PrintPath.pathless_of_effect before effect
  have original := PrintPath.common_read before
  have changed := PrintPath.common_read after
  simp only [blank,PrintPath.selected_push,Option.getD_none,Option.getD_some] at original changed
  have osPayloads := stored_payloads s records set
  refine ⟨_,_,set,effect,rel,osPayloads,valid,before,after,original,?_,?_⟩
  · intro dest file w₀ w₁ opened
    have reached := reached_admitted text dest file src _ w₀ w₁ opened native (by simp [admitted]) input.cache set
    rwa [publication text dest file src _ native (by simp [input.machine]) (by simp [linuxMips32,input.wide]) rel osPayloads.1] at reached
  · intro file w₀ w₁ opened
    exact PrintedPath.line _ _ _ _ _ opened changed

#print axioms source_set_print
end Patchelf.Research.NativeSetFile.Elected
