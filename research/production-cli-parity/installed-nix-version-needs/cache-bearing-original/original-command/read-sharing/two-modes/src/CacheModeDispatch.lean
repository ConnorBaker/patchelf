import FlagPathStep
open Patchelf Patchelf.Research.FreshPath
namespace CacheFitImage.TwoMode
open Elf CLI
private theorem pb (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
private theorem ioOk (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
private theorem unit_tail (action : IO (Unit × FlagFileState)) :
    (do let p ← action; pure ((),p.2)) = action := by
  funext w
  change EST.bind action _ w = action w
  cases result : action w <;> simp only [EST.bind,result] <;> rfl

theorem dispatch_when (opts : Options) (dest : String) (files : Array String) (src text : ByteArray)
    (pe : ParsedElf) (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
      (·.type == Layout.ShType.SHT_NOBITS) = false)
    (rp : Run.dynStrings pe.elf .runpath = .ok runpaths) (op : Run.dynStrings pe.elf .rpath = .ok rpaths)
    (mode : Bool := true)
    : (flagRunActions {flags := if mode then ["--force-rpath"] else [], values := [("--output",.inl dest),("--set-rpath",.inr text)],files := files} opts true).run
       (initialPathState src pe) =
       (do
         let old := runpaths.getLast?.orElse (fun _ => rpaths.getLast?)
         if old != some text then flagDropResolutionCache
         let conv := if opts.forceRpath then runpaths.getLast?.isSome
           else rpaths.getLast?.isSome && runpaths.getLast?.isNone
         if conv || (!text.isEmpty || old.isSome) && old != some text then flagReplacePathBytes opts text : FlagRun Unit).run
          (initialPathState src pe) := by
  have last (xs : List ByteArray) : ((fun x : List ByteArray => x.getLast?) <$> liftM (pure xs : IO _) : FlagRun _) = pure xs.getLast? := rfl
  have noNeeded (b : ByteArray) (e : ElfFile) : (removeNeededManyBytes b e []).mapError CliError.message = .ok .silent := rfl
  have noVersions (b : ByteArray) (e : ElfFile) : clearVersionsManyBytes b e [] = .ok .silent := rfl
  have silent : flagStep (.ok .silent) .clearVersion = pure () := rfl
  have liftSilent : (liftM (pure RunResult.silent : IO _) : FlagRun _) = pure RunResult.silent := rfl
  simp at named
  cases mode <;> simp [flagRunActions,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.value,FlagArgs.pathValue,
    FlagArgs.byteStrings,List.lookup,StateT.run_bind,StateT.run_pure,StateT.run_get,
    initialPathState,ProgramEditSource.ofInput,named,flagDynStrings,rp,op,
    ioOk,pb,last,noNeeded,noVersions,silent,liftSilent]
  all_goals split <;> split <;> split <;> simp_all [StateT.run_bind,StateT.run_pure,StateT.run_get,pb,unit_tail]
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.dispatch_when
