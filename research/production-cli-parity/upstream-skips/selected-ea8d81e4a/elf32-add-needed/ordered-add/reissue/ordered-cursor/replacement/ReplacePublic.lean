import ReplaceSource
import Publication
open Patchelf Elf CLI ClassView StoredNeeded NeededReplacement
namespace ReplaceSource
def bare (old name : ByteArray) : FlagArgs := {
  values := [("--output",.inl "dest")]
  replacements := [(old,name)] }
private theorem ioPure (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
private theorem finish (act : IO Unit) : (act >>= pure) = act := by
  funext w; change EST.bind _ _ w = _; cases h : act w <;> simp only [EST.bind,h] <;> rfl
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
theorem barePublication (opts : Options) (file : System.FilePath) (h : linuxMips32 src = false)
    (old name : ByteArray) (cert : {b // OrderedAdd.DependencyMeaning src b (.request [] [] [(old,name)])})
    (cursor : checkedDependencyEdit src out (.request [] [] [(old,name)])=.ok cert)
    (cache : ∃ sp, (noRuntimeCache src.size).run src = .ok ((),sp) ∧
      (noRuntimeCache out.size).run out = .ok ((),sp)) (ops : retainForeignOperands src cert.val = .ok ()) :
    publishPathOrNeeded (bare old name) opts file src out none (replacementAlternative (bare old name) src) false (some (.request [] [] [(old,name)])) =
      CompiledDependencies.writeOutput (opts.outputPath.getD file) cert.val := by
  obtain ⟨sp,l,r⟩ := cache
  have safe : cachePublication src out (replacementAlternative (bare old name) src) = .ok out := by
    unfold cachePublication
    by_cases diff : ((src[4]? == some 1 || src[5]? == some 2) && src != out) = true <;> simp [diff,l,r,pure,Except.pure,bind,Except.bind]
  have no : ordinaryI386Imports (bare old name) src = none := rfl
  have path : (bare old name).ordinaryPathSet = false := rfl
  unfold publishPathOrNeeded
  simp only [cacheRemovalPublication,Bool.false_and,Bool.false_eq_true,if_false,safe,cursor,Functor.map,Except.map,IO.ofExcept,ioPure]
  change (do IO.ofExcept (retainForeignOperands src cert.val); publishPathFile (bare old name) opts file src cert.val) = _
  simp only [ops,IO.ofExcept,ioPure]
  have pathpub : publishPathFile (bare old name) opts file src cert.val =
      publishFlagFile (bare old name) opts file src cert.val none := by
    have unset : ((bare old name).pathValue "--set-rpath").isSome = false := rfl
    simp [publishPathFile,no,path,publishedMipsRoles,retainMipsRoles,h,pure,Except.pure,IO.ofExcept,ioPure,unset]
    exact finish _
  rw [pathpub]
  unfold publishFlagFile
  simp only [bare,FlagArgs.has,FlagArgs.bytesValue,FlagArgs.value,FlagArgs.pathValue,FlagArgs.byteStrings,
    FlagArgs.editsSearchPath,List.contains_nil,List.contains_cons,List.lookup_cons,List.lookup_nil,
    List.all_nil,List.all_cons,List.any_nil,Option.map_none,Option.bind_some,Option.bind_none,
    Option.getD_some,Option.isSome_none,Option.isSome_some,Option.isNone_none,Option.isNone_some,
    Sum.getRight?,Sum.elim,Option.map_some,String.reduceBEq,Bool.false_or,Bool.or_true,Bool.true_or,
    Bool.true_and,Bool.or_false,Bool.and_true,Bool.and_false,Bool.false_and,Bool.not_true,Bool.not_false,
    if_true,if_false,Bool.false_eq_true,not_false_eq_true,decide_true,beq_self_eq_true,ioPure,IO.ofExcept,bind_pure]
  by_cases diff : (cert.val != src) = true <;> simp [diff,CompiledDependencies.writeOutput,ioPure,pure,Except.pure,bind,Except.bind]
  all_goals rfl

theorem bareReached (opts : Options) (file : System.FilePath) {w w' : Void IO.RealWorld}
    (old name : ByteArray) (srcRead : IO.FS.readBinFile file w = .ok src w')
    (header : src[4]? = some 1) (run : checkedProvider src [(old,name)] 4096 = .ok out) :
    flagFile (bare old name) opts file w =
      (publishPathOrNeeded (bare old name) opts file src out none (replacementAlternative (bare old name) src) false (some (.request [] [] [(old,name)]))) w' := by
  have c32 : (src[4]? == some 1) = true := by simp [header]
  unfold flagFile
  change EST.bind (IO.FS.readBinFile file) _ w = _
  simp only [EST.bind,srcRead]
  simp only [bare,c32,ordinaryI386Set,FlagArgs.ordinaryPathSet,FlagArgs.has,FlagArgs.value,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.byteStrings,FlagArgs.editsSearchPath,
    List.contains_nil,List.contains_cons,List.lookup_cons,List.lookup_nil,List.isEmpty_cons,List.isEmpty_nil,List.any_cons,
    List.all_nil,List.all_cons,List.any_nil,List.filterMap_nil,List.filterMap_cons,Option.bind_none,Option.map_none,
    Option.isSome_none,Option.bind_some,Option.map_some,Option.getD_some,Option.isNone_none,Option.isSome_some,
    Bool.true_or,Bool.or_true,Bool.false_or,Bool.true_and,Bool.or_true,Bool.false_and,Bool.and_false,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,ioPure,String.reduceBEq,Sum.getRight?,Sum.getLeft?,Sum.elim,Bool.or_false,not_false_eq_true,
    List.length_cons,List.length_nil,Nat.reduceAdd,decide_true,decide_false,beq_self_eq_true]
  change (do let b ← IO.ofExcept (checkedProvider src [(old,name)] 4096)
             let d ← IO.ofExcept (addForeign src b [] (opts.pageSize.getD 4096) false false)
             let u ← publishPathOrNeeded (bare old name) opts file src d none (replacementAlternative (bare old name) src) false (some (.request [] [] [(old,name)]))
             pure u) w' = _
  rw [run]
  have empty : addDynamicNeededBytes out [] (opts.pageSize.getD 4096) false = .ok out := by simp [addDynamicNeededBytes,nameSet,pure,Except.pure]
  have semi : addForeign src out [] (opts.pageSize.getD 4096) false false=.ok out := by
    simp [addForeign,empty,bind,Except.bind,pure,Except.pure]
  simp only [IO.ofExcept,ioPure,semi]
  change ((publishPathOrNeeded (bare old name) opts file src out none (replacementAlternative (bare old name) src) false (some (.request [] [] [(old,name)]))) >>= pure) w' = _
  rw [finish]
  rfl
end ReplaceSource
