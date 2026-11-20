import ChoiceResult
import PreparedFile
import OldFrame
import ForcedPublish
import CleanupSource
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace OriginalComparison.ForceCLI
open Patchelf.Research FreshPath
set_option maxHeartbeats 650000
private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
section
attribute [local irreducible] flagRunActions FileTrailer.split FileTrailer.restore MappedPathSet.cleanup parse pathNameSource validateBytes ProgramEditSource.ofInput commandSectionNames
set_option linter.unusedSimpArgs false in
private theorem ordinary {force : Bool} (f : FileSource src text dest force)
    (files : Array String) (dbg : Bool) (next : FlagFileState)
    (acted : (flagRunActions (args text dest files force) (singleOptions dest dbg force) true).run
      ⟨ProgramEditSource.ofInput src f.pe,none,none⟩ = pure ((),next))
    (notes : next.notes = none) (bytes : next.bytes = emit src f.plan.words)
    (restored : ByteArray) (trailer : FileTrailer.restore src f.pe.elf (FileTrailer.split src f.pe.elf) (emit src f.plan.words) = .ok restored)
    (choice : restored = emit src f.plan.words ∨ (emit src f.plan.words).size < restored.size)
    (single : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row])
    (fits : text.size ≤ f.plan.slot.stop) :
    ordinaryPathBody (args text dest files force) (singleOptions dest dbg force) src true f.pe = pure (emit src f.plan.words) := by
  have cleaned := Fitting.ordinary_cleanup src (emit src f.plan.words) f.roles f.skip
  have valid : validateBytes (emit src f.plan.words) = .ok () := by
    simp [validateBytes,f.validation.result,f.validation.validation]
  unfold ordinaryPathBody
  have clobber : (args text dest files force).has "--no-clobber-old-sections" = false := by cases force <;> rfl
  have renames : (args text dest files force).renames.isEmpty = true := rfl
  have paths : (args text dest files force).pathValue "--set-rpath" = some text := rfl
  have noabi : (args text dest files force).value "--set-os-abi" = none := rfl
  have framed := OriginalComparison.framed f.plan single fits src.size
  have framed' : framedPathFile? src (emit src f.plan.words) src.size f.pe.elf text force =
      some (emit src f.plan.words) := by
    have full : (emit src f.plan.words).extract 0 src.size = emit src f.plan.words := by
      simpa only [emit_size] using (ByteArray.extract_zero_size (b := emit src f.plan.words))
    simpa only [full,singleOptions] using framed
  have mode : (singleOptions dest dbg force).forceRpath = force := rfl
  rcases choice with rfl | larger
  · simp only [clobber,Bool.false_eq_true,if_false,f.full,acted,bytes,trailer,IO.ofExcept,leftIO,
      f.see,cleaned,Nat.sub_self,Nat.add_zero,Nat.lt_irrefl,ite_self,renames,Bool.not_true,Bool.false_and,notes,valid,Bool.true_eq,if_true]
  · simp only [clobber,Bool.false_eq_true,if_false,f.full,acted,bytes,trailer,IO.ofExcept,leftIO,
      f.see,cleaned,Nat.sub_self,Nat.add_zero,larger,ite_self,renames,Bool.not_true,Bool.false_and,notes,valid,
      Bool.true_eq,if_true,paths,noabi,mode,framed',Option.getD_some]

end
set_option linter.unusedSimpArgs false in
theorem phase {force : Bool} (f : FileSource src text dest force) (file : String) (dbg : Bool)
    (restored : ByteArray) (trailer : FileTrailer.restore src f.pe.elf (FileTrailer.split src f.pe.elf) (emit src f.plan.words) = .ok restored)
    (choice : restored = emit src f.plan.words ∨ (emit src f.plan.words).size < restored.size)
    (single : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row])
    (fits : text.size ≤ f.plan.slot.stop) (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w = .ok src w') :
    flagFile (args text dest #[file] force) (singleOptions dest dbg force) ⟨file⟩ w =
      (do output ⟨dest⟩ (emit src f.plan.words); warning src (emit src f.plan.words)) w' := by
  let cfg := singleOptions dest dbg force
  let plan : OriginalComparison.Source cfg src text f.pe.elf := { f.plan with schedule := f.plan.schedule }
  let out := emit src f.plan.words
  obtain ⟨t,opened,has,meaning,_,version,rel,objects⟩ := VersionSupport.Fitting.publication_facts f.see f.changed f.check
  have chosen : flagPathResult cfg (initialPathState src f.pe) text = .ok (.bytes out) :=
    OriginalComparison.flagSource (st := initialPathState src f.pe) (text := text) (opts := cfg) plan rfl f.chosen
  have step := flag_path_step cfg text src out f.pe f.validation.pe f.parseOld f.validation.result f.reads rel chosen
  have acted := (f.action.actions cfg rfl dest #[file]).trans step
  have regular := ordinary f #[file] dbg _ acted rfl rfl restored trailer choice single fits
  obtain ⟨elected,goal,effect⟩ := f.ready.facts f.see f.check
  have native : (src[4]? == some 1 || src[5]? == some 2) = false := by rw [f.arch.1,f.arch.2.1]; rfl
  have low := publish text dest #[file] ⟨file⟩ cfg src out f.roles t f.arch.1 f.arch.2.1 f.arch.2.2
      f.changed f.ready.plain elected has opened (goal.trans (congrArg Except.ok meaning.symm)) version objects f.os rel (mode := force)
  have input : ordinaryPathInput (args text dest #[file] force) src = pure f.pe := by
    unfold ordinaryPathInput
    simp only [f.parseOld,Except.mapError,IO.ofExcept,leftIO,f.sectionNames,f.kind,Bool.false_eq_true,if_false]
  change PathOccurrences.check src f.roles text force out = .ok out at effect
  have repair : PathOccurrences.checkOrRepair src f.roles text force out = .ok out := by
    simp [PathOccurrences.checkOrRepair,effect]
  have selected : preferredPathOutput (args text dest #[file] force) cfg src = pure out := by
    have uri : (args text dest #[file] force).pathValue "--set-rpath" = some text := rfl
    have clobber : (args text dest #[file] force).has "--no-clobber-old-sections" = false := by cases force <;> rfl
    have mode : cfg.forceRpath = force := rfl
    have debug : cfg.debug = dbg := rfl
    unfold preferredPathOutput
    cases dbg <;> cases g : directSource src text f.pe.elf f.roles <;>
      simp [input,uri,clobber,mode,debug,f.direct,g,regular,f.see,repair,IO.ofExcept,leftIO,out,cfg]
  exact (preferred text dest #[file] cfg ⟨file⟩ src out native selected w w' read (mode := force)).trans (congrFun low w')

end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.phase
