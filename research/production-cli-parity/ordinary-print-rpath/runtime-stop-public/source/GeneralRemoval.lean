import RemovalInput
namespace Patchelf.Research.GeneralRemoval
open Elf CLI
theorem drop {pe : ParsedElf} (cache : ResolutionCache.prepareEdit body pe.elf = .ok (body,indices,frame)) :
    flagDropResolutionCache.run (start body pe) = pure ((),{start body pe with notes := frame}) := by
  unfold flagDropResolutionCache
  simp only [StateT.run_bind,StateT.run_get,pb]
  dsimp only [start,ProgramEditSource.ofInput] at *
  simp only [cache,ioOk,StateT.run_monadLift]
  cases frame <;> simp [pb] <;> funext w <;> conv => lhs; whnf
  all_goals
    change (dite ((body == body && (none : Option ByteArray).isNone) = true) _ _ : FlagRun Unit) _ w = _
    rw [dif_pos (by simp [selfBytes])]
    rfl

theorem step {raw body : ByteArray} {pe : ParsedElf} (changed : (raw == body) = false)
    (edit : (ProgramEditSource.ofInput body pe).step raw true = .ok next) :
    (flagStep (.ok (.bytes raw)) .path).run {start body pe with notes := frame} =
      pure ((),⟨next,none,frame⟩) := by
  funext w
  conv => lhs; whnf
  change (dite ((raw == body && (none : Option ByteArray).isNone) = true) _ _ : FlagRun Unit) _ w = _
  rw [dif_neg (by simp [changed])]
  dsimp only [start] 
  rw [show (OldSections.Edit.path == .path) = true from rfl,edit]
  rfl
theorem actions (dest : String) (pe : ParsedElf) (body raw : ByteArray)
    (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
      (·.type == Layout.ShType.SHT_NOBITS) = false)
    (rp : Run.dynStrings pe.elf .runpath = .ok runpaths) (op : Run.dynStrings pe.elf .rpath = .ok rpaths)
    (cache : ResolutionCache.prepareEdit body pe.elf = .ok (body,indices,frame))
    (remove : ClassView.removeRuntimePaths body = .ok raw) (changed : (raw == body) = false)
    (edit : (ProgramEditSource.ofInput body pe).step raw true = .ok next) :
    (flagRunActions (request dest) (opts dest)).run (start body pe) = pure ((),⟨next,none,frame⟩) := by
  have dropped := drop cache
  have edited := step (frame:=frame) changed edit
  dsimp only [start,ProgramEditSource.ofInput] at dropped edited
  have last (xs : List ByteArray) : ((fun x : List ByteArray => x.getLast?) <$> liftM (pure xs : IO _) : FlagRun _) = pure xs.getLast? := rfl
  have noNeeded (b : ByteArray) (e : ElfFile) : (removeNeededManyBytes b e []).mapError CliError.message = .ok .silent := rfl
  have noVersions (b : ByteArray) (e : ElfFile) : clearVersionsMany b e [] = .ok .silent := rfl
  have silent : flagStep (.ok .silent) .clearVersion = pure () := rfl
  simp at named
  simp [flagRunActions,request,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.value,FlagArgs.pathValue,
    FlagArgs.byteStrings,FlagArgs.strings,List.lookup,StateT.run_bind,StateT.run_pure,StateT.run_get,
    start,ProgramEditSource.ofInput,named,flagDynStrings,rp,op,remove,dropped,edited,
    ioOk,pb,last,noNeeded,noVersions,silent]
#print axioms actions
end Patchelf.Research.GeneralRemoval
