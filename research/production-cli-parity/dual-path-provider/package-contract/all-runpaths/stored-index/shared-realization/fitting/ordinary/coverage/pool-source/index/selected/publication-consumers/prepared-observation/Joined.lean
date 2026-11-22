import Outer
import CompactCommit
open Patchelf Patchelf.Elf Patchelf.CLI
namespace PreparedReview
def checkedPath (a : FlagArgs) (opts : Options)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray))) := none)
    (original : { r // r = ordinaryI386Imports a input } := ⟨ordinaryI386Imports a input,rfl⟩) : Except String (ByteArray × Option ByteArray) := do
  let published := Id.run do
    unless a.ordinaryPathSet do return out
    if let some placed := ClassView.lowerExecHeaders input out (opts.pageSize.getD 4096) then
      if (validateBytes placed).isOk && (ClassView.retainRuntimeRelocations out placed).isOk then
        if let .ok groups := ClassView.roleNotes out then
          if ((ClassView.NoteFrame.byUse groups).check placed).isOk then return placed
    return out
  let removal := (a.has "--remove-rpath" || (a.bytesValue "--remove-needed").isSome) &&
    !(a.has "--shrink-rpath") && a.replacements.isEmpty && a.renames.isEmpty &&
    ["--set-rpath","--add-rpath","--set-soname","--add-needed"].all (fun k => (a.bytesValue k).isNone)
  let action := if removal then some (ClassView.keptDynamicStrings (a.byteStrings "--remove-needed")
    (a.has "--remove-rpath")) else none
  publishedMipsRoles a opts input published action
  let mut enrolled := ClassView.stringRefTag
  if let some before := original.val then
    checkI386Imports before published
    enrolled := ClassView.pathStringTag
  let bytes ← flagBytes a opts input published roleGoal (enrolled := enrolled)
  return (bytes,if input != out && (a.pathValue "--set-rpath").isSome then some out else none)

def checkedNeeded (a : FlagArgs) (opts : Options)
    (input out : ByteArray) (roleGoal : Option (List (Array (Nat × ByteArray))) := none)
    (alternative : Unit → Except String ByteArray := fun _ => .error "")
    (invalidateCache : Bool := false) : Except String (ByteArray × Option ByteArray) := do
  let out ← cacheRemovalPublication input out alternative invalidateCache
  if a.editsSearchPath then ClassView.retainRuntimeRelocations input out
  if !a.replacements.isEmpty then NeededReplacement.retainForeignOperands input out
  checkedPath a opts input out roleGoal


private theorem through (x : Except String α) (k : α → Except String β) (j : α → Except String γ) (f : β → γ)
    (h : ∀ a, j a = (k a).map f) : (x >>= j) = (x >>= k).map f := by cases x <;> first | rfl | apply h

private theorem pack (a : FlagArgs) (src out : ByteArray) (x : Except String ByteArray) :
    (do let b ← x; return (b,if src != out && (a.pathValue "--set-rpath").isSome then some out else none)) =
    ((do let b ← x; return (b,out)) : Except String (ByteArray × ByteArray)).map (warningResult a src) := by
  cases x <;> rfl

theorem pathData (a : FlagArgs) (opts : Options) (src out : ByteArray)
    (goal : Option (List (Array (Nat × ByteArray)))) (original : { r // r = ordinaryI386Imports a src }) :
    checkedPath a opts src out goal original = (pathBytes a opts src out goal original).map (warningResult a src) := by
  unfold checkedPath pathBytes
  apply through
  intro _
  cases original.val <;> dsimp only
  · apply pack
  · apply through
    intro _
    apply pack

private theorem mapBind (f : β → γ) (x : Except String α) (k : α → Except String β) :
    (x >>= k).map f = (x >>= fun v => (k v).map f) := by cases x <;> rfl

theorem neededData (a : FlagArgs) (opts : Options) (src out : ByteArray)
    (goal : Option (List (Array (Nat × ByteArray)))) (alternative : Unit → Except String ByteArray)
    (invalidate : Bool) :
    checkedNeeded a opts src out goal alternative invalidate =
      (pathOrNeededBytes a opts src out goal alternative invalidate).map (warningResult a src) := by
  unfold checkedNeeded pathOrNeededBytes
  simp only [pathData,apply_ite,mapBind]

private theorem actions (a : FlagArgs) (opts : Options) (path : System.FilePath) (src : ByteArray)
    (x : Except String (ByteArray × ByteArray)) :
    x.map (writePath a opts path src) = (x.map (warningResult a src)).map (commitPrepared a opts path src) := by
  cases x with
  | error _ => rfl
  | ok p => exact congrArg Except.ok (pathCommit a opts path src p).symm

private theorem realize (x : Except String α) (f : α → IO Unit) :
    (do (← IO.ofExcept (x.map f))) = (do f (← IO.ofExcept x)) := by cases x <;> rfl

theorem flags (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (src out : ByteArray) (goal : Option (List (Array (Nat × ByteArray)))) (enrolled : Nat → Bool) :
    publishFlagFile a opts path src out goal enrolled =
      (do commitPrepared a opts path src (← IO.ofExcept (flagBytes a opts src out goal enrolled),none)) := by
  rw [publishFlagFile,flag_equal,realize]
  simp only [noWarningCommit]

theorem path (a : FlagArgs) (opts : Options) (file : System.FilePath)
    (src out : ByteArray) (goal : Option (List (Array (Nat × ByteArray))))
    (original : { r // r = ordinaryI386Imports a src }) :
    publishPathFile a opts file src out goal original =
      (do commitPrepared a opts file src (← IO.ofExcept (checkedPath a opts src out goal original))) := by
  rw [publishPathFile,path_equal,actions,← pathData,realize]

theorem needed (a : FlagArgs) (opts : Options) (file : System.FilePath)
    (src out : ByteArray) (goal : Option (List (Array (Nat × ByteArray))))
    (alternative : Unit → Except String ByteArray) (invalidate : Bool) :
    publishPathOrNeeded a opts file src out goal alternative invalidate =
      (do commitPrepared a opts file src (← IO.ofExcept (checkedNeeded a opts src out goal alternative invalidate))) := by
  rw [publishPathOrNeeded,needed_equal,actions,← neededData,realize]

#print axioms flags
#print axioms path
#print axioms needed
end PreparedReview
