import Law
open Patchelf Patchelf.Elf Patchelf.CLI
namespace PreparedReview
private theorem mapBind (f : β → γ) (x : Except String α) (k : α → Except String β) :
    (x >>= k).map f = (x >>= fun v => (k v).map f) := by cases x <;> rfl
private theorem combine (x : Except String ByteArray) (a : FlagArgs) (opts : Options) (path : System.FilePath) (src out : ByteArray) :
    (do let w ← x.map (writeBytes a opts path src)
        return do w; if src != out && (a.pathValue "--set-rpath").isSome then warnKeptSymbol src out) =
    ((do let b ← x; return (b,out)) : Except String (ByteArray × ByteArray)).map (writePath a opts path src) := by
  cases x <;> rfl

private theorem through (x : Except String α) (k : α → Except String β) (j : α → Except String γ) (f : β → γ)
    (h : ∀ a, j a = (k a).map f) : (x >>= j) = (x >>= k).map f := by cases x <;> first | rfl | apply h

theorem path_equal (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (src out : ByteArray) (goal : Option (List (Array (Nat × ByteArray))))
    (original : { r // r = ordinaryI386Imports a src })
:
    preparePathFile a opts path src out goal original =
      (pathBytes a opts src out goal original).map (writePath a opts path src) := by
  unfold preparePathFile pathBytes
  apply through
  intro _
  cases original.val <;> dsimp only
  · rw [flag_equal,combine]
    rfl
  · apply through
    intro _
    rw [flag_equal,combine]
    rfl


theorem needed_equal (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (src out : ByteArray) (goal : Option (List (Array (Nat × ByteArray))))
    (alternative : Unit → Except String ByteArray) (invalidate : Bool)
:
    preparePathOrNeeded a opts path src out goal alternative invalidate =
      (pathOrNeededBytes a opts src out goal alternative invalidate).map (writePath a opts path src) := by
  unfold preparePathOrNeeded pathOrNeededBytes
  simp only [path_equal,apply_ite,mapBind]

end PreparedReview
