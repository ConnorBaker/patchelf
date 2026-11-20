import DebugEquations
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
private theorem ordinary (f : FileSource src text dest)
    (files : Array String) (dbg : Bool) (next : FlagFileState)
    (acted : (flagRunActions (args text dest files) (singleOptions dest dbg) true).run
      ⟨ProgramEditSource.ofInput src f.pe,none,none⟩ = pure ((),next))
    (notes : next.notes = none) (bytes : next.bytes = emit src f.plan.words)
    (restored : ByteArray) (trailer : FileTrailer.restore src f.pe.elf (FileTrailer.split src f.pe.elf) (emit src f.plan.words) = .ok restored)
    (choice : restored = emit src f.plan.words ∨ (emit src f.plan.words).size < restored.size)
    (single : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row])
    (fits : text.size ≤ f.plan.slot.stop) :
    ordinaryPathOutput (args text dest files) (singleOptions dest dbg) src true = pure (emit src f.plan.words) := by
  have cleaned := Fitting.ordinary_cleanup src (emit src f.plan.words) f.roles f.skip
  have valid : validateBytes (emit src f.plan.words) = .ok () := by
    simp [validateBytes,f.validation.result,f.validation.validation]
  rw [ordinaryPathOutput]
  simp only [f.parseOld,Except.mapError,IO.ofExcept,leftIO]
  simp only [f.sectionNames, IO.ofExcept,leftIO,f.kind,Bool.false_eq_true,if_false]
  have clobber : (args text dest files).has "--no-clobber-old-sections" = false := rfl
  have renames : (args text dest files).renames.isEmpty = true := rfl
  have paths : (args text dest files).pathValue "--set-rpath" = some text := rfl
  have noabi : (args text dest files).value "--set-os-abi" = none := rfl
  have framed := OriginalComparison.framed f.plan single fits src.size
  have framed' : framedPathFile? src (emit src f.plan.words) src.size f.pe.elf text true =
      some (emit src f.plan.words) := by
    have full : (emit src f.plan.words).extract 0 src.size = emit src f.plan.words := by
      simpa only [emit_size] using (ByteArray.extract_zero_size (b := emit src f.plan.words))
    simpa only [full,singleOptions] using framed
  have mode : (singleOptions dest dbg).forceRpath = true := rfl
  rcases choice with rfl | larger
  · simp only [clobber,Bool.false_eq_true,if_false,f.full,acted,bytes,trailer,IO.ofExcept,leftIO,
      f.see,cleaned,Nat.sub_self,Nat.add_zero,Nat.lt_irrefl,ite_self,renames,Bool.not_true,Bool.false_and,notes,valid,Bool.true_eq,if_true]
  · simp only [clobber,Bool.false_eq_true,if_false,f.full,acted,bytes,trailer,IO.ofExcept,leftIO,
      f.see,cleaned,Nat.sub_self,Nat.add_zero,larger,ite_self,renames,Bool.not_true,Bool.false_and,notes,valid,
      Bool.true_eq,if_true,paths,noabi,mode,framed',Option.getD_some]

end
theorem phaseWith (explicit : Bool) (f : FileSource src text dest) (file : String) (dbg : Bool)
    (restored : ByteArray) (trailer : FileTrailer.restore src f.pe.elf (FileTrailer.split src f.pe.elf) (emit src f.plan.words) = .ok restored)
    (choice : restored = emit src f.plan.words ∨ (emit src f.plan.words).size < restored.size)
    (single : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row])
    (fits : text.size ≤ f.plan.slot.stop) (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w = .ok src w') :
    flagFile (if explicit then DebugEquations.explicitArgs text dest #[file] else args text dest #[file]) (singleOptions dest dbg) ⟨file⟩ w =
      (do output ⟨dest⟩ (emit src f.plan.words); warning src (emit src f.plan.words)) w' := by
  let cfg := singleOptions dest dbg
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
      f.changed f.ready.plain elected has opened (goal.trans (congrArg Except.ok meaning.symm)) version objects f.os rel
  cases explicit with
  | false => exact (preferred text dest #[file] cfg ⟨file⟩ src out f.roles native f.see regular effect w w' read).trans (congrFun low w')
  | true =>
    have ordinary := (DebugEquations.preferredWriter text src dest #[file] cfg).trans regular
    have pub := (DebugEquations.publication text src out dest #[file] cfg ⟨file⟩).trans low
    exact (preferredFor (DebugEquations.explicitArgs text dest #[file]) text cfg ⟨file⟩ src out f.roles
      rfl rfl rfl native f.see ordinary effect w w' read).trans (congrFun pub w')

theorem phase (f : FileSource src text dest) (file : String) (dbg : Bool)
    (restored : ByteArray) (trailer : FileTrailer.restore src f.pe.elf (FileTrailer.split src f.pe.elf) (emit src f.plan.words) = .ok restored)
    (choice : restored = emit src f.plan.words ∨ (emit src f.plan.words).size < restored.size)
    (single : (f.pe.elf.dynamic.getD #[]).filter (·.isRpathish) = #[f.plan.row])
    (fits : text.size ≤ f.plan.slot.stop) (w w' : Void IO.RealWorld) (read : IO.FS.readBinFile ⟨file⟩ w = .ok src w') :
    flagFile (args text dest #[file]) (singleOptions dest dbg) ⟨file⟩ w =
      (do output ⟨dest⟩ (emit src f.plan.words); warning src (emit src f.plan.words)) w' :=
  phaseWith false f file dbg restored trailer choice single fits w w' read


end OriginalComparison.ForceCLI
#print axioms OriginalComparison.ForceCLI.phase
