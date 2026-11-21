import ShippingPublic
import PathPhase
open Patchelf Elf CLI ClassView
namespace Mixed

private theorem pureIO (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl
private theorem finish (act : IO Unit) : (act >>= pure) = act := by
  funext w; change EST.bind _ _ w = _; cases h : act w <;> simp only [EST.bind,h] <;> rfl
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000 in
theorem dispatch {w w' : Void IO.RealWorld} (file : System.FilePath)
    (read : IO.FS.readBinFile file w = .ok src w')
    (header : src[4]? = some 1) (opts : Options) (mode : opts.forceRpath=false)
    (original : PLift (∀ page keep, setClassPath src "$ORIGIN/a".toUTF8 false none page keep = .ok src)) :
    flagFile (args false) opts file w = (do
      Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
      publishPathOrNeeded (args false) opts file src (← foreignPathFlags (args false) src)) w' := by
  have class32 : (src[4]? == some 1) = true := by simp [header]
  have joined : (do pure PUnit.unit; pure src : Except String ByteArray) = .ok src := rfl
  unfold flagFile
  change EST.bind (IO.FS.readBinFile file) _ w = _
  simp only [EST.bind,read]
  simp (config := {iota := true}) only [args,mode,class32,ordinaryI386Set,FlagArgs.ordinaryPathSet,
    FlagArgs.has,FlagArgs.value,FlagArgs.pathValue,FlagArgs.bytesValue,FlagArgs.byteStrings,FlagArgs.editsSearchPath,
    List.contains_nil,List.contains_cons,List.lookup_cons,List.lookup_nil,List.isEmpty_cons,List.isEmpty_nil,
    List.all_nil,List.all_cons,List.any_nil,List.filterMap_nil,List.filterMap_cons,Option.bind_none,Option.map_none,
    Option.isSome_none,Option.bind_some,Option.map_some,Option.getD_some,Option.isNone_none,Option.isSome_some,
    Bool.true_or,Bool.or_true,Bool.false_or,Bool.true_and,Bool.and_true,Bool.false_and,Bool.and_false,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,pureIO,String.reduceBEq,Sum.getRight?,Sum.getLeft?,names,Sum.elim,Bool.or_false,not_false_eq_true,
    joined,finish,original.down,decide_true,decide_false,beq_self_eq_true]
  try rfl
end Mixed
#print axioms Mixed.dispatch
