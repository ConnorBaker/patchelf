import OriginalNativeSet
import NativeSetIngress
namespace Patchelf.Research.NativeSetIngress
open Patchelf Elf CLI ClassView StoredRunpath NativeSetFile

/-- Reaching the same original bytes and resolved request at the ordinary process
boundary suffices to derive the concrete write and the independently reopened effect. -/
theorem source_main (s : Source v src raw r ss i) (input : Original src)
    (records : (qualifyingRecords s).isOk = true) (resources : (nativeResources s).isOk = true)
    (word dest : String) (initial entered : Void IO.RealWorld)
    (resolved : resolvePathValue word 2 true initial = .ok raw entered)
    (literal : dest.startsWith "@" = false) (named : dest ≠ "")
    (sourceRead : NeededPublic.Reached src entered) :
    ∃ out, setClassPath src raw false none 4096 false = .ok out ∧
      InsertPathEffect splitObserve src out (29,raw) ∧ retainRuntimeRelocations src out = .ok () ∧
      validateBytes out = .ok () ∧
      main (argv word dest) initial = NeededPublic.commandAction (action raw src out dest) entered := by
  obtain ⟨out,set,effect,rel,valid,_⟩ := source_validated s records resources
    (page:=4096) (keepOld:=false)
  exact ⟨out,set,effect,rel,valid,main_output_at word dest raw src out initial entered resolved literal named
    sourceRead (by simp [input.wide,input.little]) input.parsed (by simp [valid,Except.isOk,Except.toBool])
    input.cache set (by simp [input.machine]) (by simp [linuxMips32,input.wide]) rel⟩
end Patchelf.Research.NativeSetIngress
#print axioms Patchelf.Research.NativeSetIngress.source_main
