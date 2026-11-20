import FlagStep
namespace Patchelf.Research.TinyInterpreter
open Elf CLI
private theorem ignore (x : α) (k : α → FlagRun β) : (pure x >>= k : FlagRun β) = k x := rfl
private theorem leftIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
private theorem liftGood (x : α) : (liftM (IO.ofExcept (Except.ok (ε:=String) x)) : FlagRun α) = pure x := rfl
private theorem stateGet (k : FlagFileState → FlagRun α) (st : FlagFileState) :
    (get >>= k).run st = (k st).run st := rfl
private theorem silent (e : OldSections.Edit) : flagStep (.ok .silent) e = pure () := rfl
private theorem clear (bs : ByteArray) (e : ElfFile) : clearVersionsMany bs e [] = .ok .silent := rfl
private theorem remove (bs : ByteArray) (e : ElfFile) : removeNeededManyBytes bs e [] = .ok .silent := rfl
set_option linter.unusedSimpArgs false in
set_option maxRecDepth 8192 in
theorem actionState (src out : ByteArray) (opts : Options) (dest : String) (next : ProgramEditSource)
    (enc : interpreterBytes opts src original newPath = .ok out)
    (done : (ProgramEditSource.ofInput src parsed).step out (setInterp := some newPath) = .ok next) :
    (flagRunActions (normalArgs dest) opts).run ⟨ProgramEditSource.ofInput src parsed,none,none⟩ =
      pure ((), ⟨next,none,none⟩) := by
  have reader : (original.interp == some (newPath.push 0)) = false := by with_unfolding_all rfl
  have present : original.interp.isNone = false := by with_unfolding_all rfl
  have state := stepState out _ _ done
  have noFlag (key : String) : (normalArgs dest).has key = false := rfl
  have set_os_abi : (normalArgs dest).value "--set-os-abi" = none := rfl
  have set_soname : (normalArgs dest).bytesValue "--set-soname" = none := rfl
  have set_interpreter : (normalArgs dest).bytesValue "--set-interpreter" = some newPath := rfl
  have set_rpath : (normalArgs dest).pathValue "--set-rpath" = none := rfl
  have add_rpath : (normalArgs dest).pathValue "--add-rpath" = none := rfl
  have clear_symbol_version : (normalArgs dest).strings "--clear-symbol-version" = [] := by simp [FlagArgs.strings,normalArgs]
  have add_needed : (normalArgs dest).byteStrings "--add-needed" = [] := rfl
  have remove_needed : (normalArgs dest).byteStrings "--remove-needed" = [] := rfl
  have noRep : (normalArgs dest).replacements.isEmpty = true := rfl
  unfold flagRunActions
  simp only [noFlag,set_os_abi,set_soname,set_interpreter,set_rpath,add_rpath,clear_symbol_version,add_needed,remove_needed,noRep,Bool.false_eq_true,if_false,Bool.false_or,Bool.and_false,Bool.or_false,Bool.not_false,Bool.not_true,List.isEmpty_nil,Option.isSome_none,Option.orElse]
  try dsimp only
  simp only [↓ignore]
  rw [stateGet]
  try rw [stateGet]
  dsimp only
  have sourceElf : (ProgramEditSource.ofInput src parsed).parsed.elf = original := rfl
  have sourceBytes : (ProgramEditSource.ofInput src parsed).bytes = src := rfl
  have mapped : (RunResult.bytes <$> interpreterBytes opts src original newPath) = .ok (.bytes out) := by rw [enc]; rfl
  simp only [sourceElf,sourceBytes,reader,present,Bool.false_and,Bool.not_false,Bool.and_true,
    show newPath.isEmpty = false by decide,Bool.true_eq,Bool.false_eq_true,if_true,if_false,mapped,↓ignore,
    clear, remove, Except.mapError, silent]
  rw [StateT.run_bind,state,leftIO,stateGet]
  simp only [liftGood,↓ignore,ite_self]
  rw [stateGet,stateGet]
  rfl
end Patchelf.Research.TinyInterpreter
