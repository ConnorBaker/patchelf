import ElectedSource
import NativeArchRead
namespace Patchelf.Research.NativeSetFile.Elected
open Elf CLI ClassView StoredRunpath CommonPool

structure Roundtrip (src text middle : ByteArray) (r : Read) (refs : Array (Nat × ByteArray))
    : Prop extends SetPrint src text middle r refs where
  remove : removePreferred middle = .ok src
  reverseRoles : retainRuntimeRelocations middle src = .ok ()
  removeIO : ∀ dest file, afterRead file middle (flagFile (removal dest) (options dest) file) (output dest src)
  printRemovedIO : ∀ file, afterRead file src (flagFile PrintedPath.request {} file) (flagLine {})
  reissue : removePreferred src = .ok src

/-- Join the actual selected publication branches after the source license has
identified the emitted bytes. The public qualifier supplies these internal equations. -/
theorem join_roundtrip (a : Admitted src text) (stage : SetPrint src text middle a.reading refs)
    (restore : removePreferred middle = .ok src)
    (cached : ((StoredNeeded.noRuntimeCache middle.size).run middle).isOk = true)
    (back : retainRuntimeRelocations middle src = .ok ()) : Roundtrip src text middle a.reading refs := by
  have s := a.source
  have reading : StoredRunpath.read src = .ok (a.reading,a.trace) := by
    obtain ⟨v,⟨h,rs,sym,ns⟩,ss,i,s⟩ := a.toLocated
    simp [StoredRunpath.read,s.headerSource,s.rowsSource,s.symbolSource,s.namesSource,bind,Except.bind,
      pure,Except.pure] at *
  obtain ⟨mid,computed,changed,_⟩ := set_fresh (page:=4096) (keepOld:=false) s
  cases Except.ok.inj (computed.symm.trans stage.set)
  have middleNative := native_of changed (by simp [stage.validity,Except.isOk,Except.toBool])
  have srcNative := native_of reading a.sourceValid
  obtain ⟨_,out,_,run,_,_,_,_,_,_,got,_,_,again⟩ := original_both (page:=4096) (keepOld:=false) s a.records
  cases Except.ok.inj (run.symm.trans stage.set)
  cases Except.ok.inj (got.symm.trans restore)
  refine ⟨stage,restore,back,?_,?_,again⟩
  · intro dest file w₀ w₁ opened
    have byte (j : Nat) (lt : j < 52) := set_arch_byte s stage.set (j:=j) lt
    have reached := remove_reached dest file _ _ w₀ w₁ opened restore (by simp [middleNative,srcNative,cached])
    rwa [remove_publication dest file _ _ (by simp [byte 4 (by decide),byte 5 (by decide),
      a.original.wide,a.original.little]) (by simp [byte 18 (by decide),a.original.machine])
      (by simp [linuxMips32,byte 4 (by decide),a.original.wide]) back stage.osPayloads.2] at reached
  · intro file w₀ w₁ opened
    exact PrintedPath.line _ _ _ _ _ opened stage.sourceLine

#print axioms join_roundtrip
end Patchelf.Research.NativeSetFile.Elected
