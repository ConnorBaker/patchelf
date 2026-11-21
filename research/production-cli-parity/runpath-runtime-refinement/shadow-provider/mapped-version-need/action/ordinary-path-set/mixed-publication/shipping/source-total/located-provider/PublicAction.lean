import ShippingPublic
import OutputFrame
open Patchelf Elf CLI ClassView StoredNeeded MappedRequirements NeededReplacement
namespace MixedStorage
private theorem ioPure (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
private theorem path_only (newName : ByteArray) (opt : Options) (file : System.FilePath) (h : linuxMips32 b = false) :
    publishPathFile (Mixed.args newName false) opt file b d = (do
      publishFlagFile (Mixed.args newName false) opt file b d none
      if b != d then warnKeptSymbol b d) := by
  have no : ordinaryI386Imports (Mixed.args newName false) b = none := rfl
  have yes : (Mixed.args newName false).ordinaryPathSet = false := rfl
  have path : ((Mixed.args newName false).pathValue "--set-rpath").isSome = true := rfl
  simp [path,publishPathFile,yes,no,publishedMipsRoles,retainMipsRoles,h,pure,Except.pure,IO.ofExcept]
  try rfl

set_option smartUnfolding false
set_option linter.unusedSimpArgs false
theorem publish (newName : ByteArray) (opt : Options) (file : System.FilePath) (mode : opt.forceRpath = false)
    (header : b[4]? = some 1) (foreign : linuxMips32 b = false)
    (evidence : PathOccurrences.evidence b "$ORIGIN/a".toUTF8 false = .ok (.registered none))
    (cacheReads : ∃ ss st, (noRuntimeCache b.size).run b = .ok ((),ss) ∧ (noRuntimeCache dst.size).run dst = .ok ((),st))
    (ob : osPathPayloads b = .ok #[]) (oa : osPathPayloads dst = .ok #[])
    (roles : RoleRequest b dst (some (29,"$ORIGIN/a".toUTF8)) (Mixed.names newName) stringRefTag)
    (reloc : retainRuntimeRelocations b dst = .ok ()) (ops : retainForeignOperands b dst = .ok ()) :
    publishPathOrNeeded (Mixed.args newName false) opt file b dst = (do
      Mixed.written (opt.outputPath.getD file) dst
      if b != dst then warnKeptSymbol b dst) := by
  obtain ⟨ss,st,l,rr⟩ := cacheReads
  have cache : cachePublication b dst (fun _ => .error "") = .ok dst := by
    unfold cachePublication
    by_cases differs : ((b[4]? == some 1 || b[5]? == some 2) && b != dst) = true <;> simp [differs,l,rr,pure,Except.pure,bind,Except.bind]
  have done := Mixed.published newName opt file mode header evidence ob oa roles
  unfold publishPathOrNeeded
  simp only [cacheRemovalPublication,Bool.false_and,Bool.false_eq_true,if_false,cache,IO.ofExcept,ioPure]
  change (do IO.ofExcept (retainRuntimeRelocations b dst); IO.ofExcept (retainForeignOperands b dst); publishPathFile (Mixed.args newName false) opt file b dst) = _
  simp only [reloc,ops,IO.ofExcept,ioPure,path_only newName opt file foreign,done]
  try rfl
private theorem finish (act : IO Unit) : (act >>= pure) = act := by
  funext w; change EST.bind _ _ w = _; cases h : act w <;> simp only [EST.bind,h] <;> rfl
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000 in
theorem reached (newName : ByteArray) {w w' : Void IO.RealWorld} (file : System.FilePath)
    (read : IO.FS.readBinFile file w = .ok src w')
    (header : src[4]? = some 1) (opts : Options) (mode : opts.forceRpath=false)
    (original : ∃ why, setClassPath src "$ORIGIN/a".toUTF8 false none (opts.pageSize.getD 4096) false = .error why)
    (success : mixedPathSpelling src "$ORIGIN/a".toUTF8 (Mixed.names newName) = .ok dst) :
    flagFile (Mixed.args newName false) opts file w = (do
      publishPathOrNeeded (Mixed.args newName false) opts file src dst) w' := by
  obtain ⟨why,failed⟩ := original
  have class32 : (src[4]? == some 1) = true := by simp [header]
  have joined : (do pure PUnit.unit; pure src : Except String ByteArray) = .ok src := rfl
  unfold flagFile
  change EST.bind (IO.FS.readBinFile file) _ w = _
  simp only [EST.bind,read]
  simp (config := {iota := true}) only [Mixed.args,mode,class32,ordinaryI386Set,FlagArgs.ordinaryPathSet,
    FlagArgs.has,FlagArgs.value,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.byteStrings,FlagArgs.editsSearchPath,
    List.contains_nil,List.contains_cons,List.lookup_cons,List.lookup_nil,List.isEmpty_cons,List.isEmpty_nil,
    List.all_nil,List.all_cons,List.any_nil,List.filterMap_nil,List.filterMap_cons,Option.bind_none,Option.map_none,
    Option.isSome_none,Option.bind_some,Option.map_some,Option.getD_some,Option.isNone_none,Option.isSome_some,
    Bool.true_or,Bool.or_true,Bool.false_or,Bool.true_and,Bool.and_true,Bool.false_and,Bool.and_false,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,ioPure,String.reduceBEq,Sum.getRight?,Sum.getLeft?,Mixed.names,Sum.elim,Bool.or_false,not_false_eq_true,
    joined,finish,failed,List.length_cons,List.length_nil,Nat.reduceAdd,List.all_cons,List.all_nil,success,decide_true,decide_false,beq_self_eq_true]
  try simp only [show [("libchoice.so".toUTF8,newName)] = Mixed.names newName from rfl,success]
  try rfl
end MixedStorage
#print axioms MixedStorage.reached
