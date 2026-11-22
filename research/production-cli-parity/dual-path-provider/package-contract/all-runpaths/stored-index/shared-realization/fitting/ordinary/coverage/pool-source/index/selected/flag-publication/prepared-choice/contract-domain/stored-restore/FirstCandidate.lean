import StoredFile
import SourceLayout
import CleanupSource
open Patchelf Elf ClassView MappedPathSet CLI PackageRpath.Publication
namespace StoredPolicy

/-- Eliminate success of the entire stored chooser. After an original writer
law (e.g. ordinaryGrows), the remaining target facts are its actual semantic
and typed checks. No fallback candidate is evaluated. -/
theorem firstCandidate (src raw out : ByteArray) (s : PathNameSource) (e : ElfFile) (force : Bool)
    (shape : (!raw.isEmpty && !raw.data.contains 0)=true) (plain : raw.data.contains 0=false)
    (original : pathNameSource src=.ok (some s)) (unchanged : (check src s raw force src).isOk=false)
    (whole : (FileTrailer.split src e).body=src)
    (rights : ((ResolutionCache.cacheOwner src e).toOption == some none &&
      (s.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src e).isEmpty)=true)
    (single : PathOccurrences.multiple s=false) (skip : supported s=false ∨ bounded s=false)
    (writer : replaceMultiplePathsBytes {forceRpath:=force} src e raw=.ok (.bytes out))
    (checked : check src s raw force out=.ok out) (valid : (validateBytes out).isOk=true) :
    storedMode? src raw e force=some out := by
  obtain ⟨why,refused⟩ : ∃ why, check src s raw force src=.error why := by
    cases h : check src s raw force src with
    | error why => exact ⟨why,rfl⟩
    | ok v => simp [h,Except.isOk,Except.toBool] at unchanged
  have finishOK : finish src s raw force out=.ok out := by
    simp only [finish,Research.Fitting.ordinary_cleanup _ _ _ skip,checked,pure,Except.pure]
  have occ := occurrence_of_check plain single checked
  have eq : ((FileTrailer.split src e).body == src)=true := by rw [whole]; exact BEq.rfl
  simp only [Except.toOption] at rights
  simp only [storedMode?,shape,guard,if_pos,original,Except.toOption,bind,Option.bind_some,pure,Pure.pure,
    refused,eq,rights,writer,Except.mapError,Except.bind,Except.pure,chooseSet,finishOK,valid,occ]
/-- The actual source-elected growing layout reaches the real file commitment. The three target obligations
here are explicitly the complete check, typed validation, and OS payloads. -/
theorem firstFileOfLayout (src raw out : ByteArray) (s : PathNameSource) (pe : ParsedElf)
    (dest file : String) (opts : Options)
    (input : ordinaryPathInput (forceArgs raw dest #[file]) src=pure pe)
    (cls : src[4]?=some 2) (little : src[5]?=some 1) (machine : src[18]?=some 183)
    (shape : (!raw.isEmpty && !raw.data.contains 0)=true)
    (original : pathNameSource src=.ok (some s)) (unchanged : (check src s raw opts.forceRpath src).isOk=false)
    (whole : (FileTrailer.split src pe.elf).body=src)
    (rights : ((ResolutionCache.cacheOwner src pe.elf).toOption == some none &&
      (s.view.runtimeCacheNotes src).toOption.any List.isEmpty && (pathProgramReads src pe.elf).isEmpty)=true)
    (single : PathOccurrences.multiple s=false) (skip : supported s=false ∨ bounded s=false)
    (registered : PathOccurrences.evidence src raw opts.forceRpath=.ok (.registered (some s)))
    (force : opts.forceRpath=true)
    (layout : (sourceLayout src raw pe.elf).map (fun q => q.val.1)=.ok out)
    (changed : out≠src) (holes : StableHoles src out (FileTrailer.split src pe.elf))
    (checked : check src s raw opts.forceRpath out=.ok out) (valid : (validateBytes out).isOk=true)
    (os : ∃ x y, osPathPayloads src=.ok x ∧ osPathPayloads out=.ok y ∧ (x==y)=true) :
    (∀ w w', IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (forceArgs raw dest #[file]) opts ⟨file⟩ w =
        commitPrepared (forceArgs raw dest #[file]) opts ⟨file⟩ src (out,some out) w') ∧
    ∃ t, pathNameSource out=.ok (some t) ∧ (policies t==policies s)=true := by
  have plain : raw.data.contains 0=false := by cases h : raw.data.contains 0 <;> simp_all
  have writer : replaceMultiplePathsBytes {forceRpath:=opts.forceRpath} src pe.elf raw=.ok (.bytes out) := by
    rw [force]
    cases result : sourceLayout src raw pe.elf with
    | error why => simp [result,Except.map] at layout
    | ok p =>
      have eq : p.val.1=out := Except.ok.inj (by simpa only [result,Except.map] using layout)
      exact eq ▸ p.property
  have chosen := firstCandidate src raw out s pe.elf opts.forceRpath shape plain original unchanged
    whole rights single skip writer checked valid
  obtain ⟨write,_,seen⟩ := changedFile input cls little machine original single registered plain changed chosen holes os
  exact ⟨write,seen⟩
end StoredPolicy
