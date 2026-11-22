import Values
open Patchelf Patchelf.Elf Patchelf.CLI
namespace PreparedReview

def warningResult (a : FlagArgs) (input : ByteArray) (p : ByteArray × ByteArray) :
    ByteArray × Option ByteArray :=
  (p.1, if input != p.2 && (a.pathValue "--set-rpath").isSome then some p.2 else none)

def commitPrepared (a : FlagArgs) (opts : Options) (path : System.FilePath) (input : ByteArray)
    (result : ByteArray × Option ByteArray) : IO Unit := do
  let (out,warning) := result
  if out != input || (a.value "--output").isSome then
    let dest := opts.outputPath.getD path
    let newFile := !(← dest.pathExists)
    IO.FS.writeBinFile dest out
    if newFile && !System.Platform.isWindows then
      let chmod ← IO.Process.output { cmd := "chmod", args := #["+x", "--", dest.toString] }
      if chmod.exitCode != 0 then throw <| IO.userError chmod.stderr
  if let some subject := warning then warnKeptSymbol input subject

private theorem iobind_if (p : Prop) [Decidable p] (x y : IO Unit) (k : Unit → IO Unit) :
    ((if p then x else y) >>= k) = if p then x >>= k else y >>= k := by split <;> rfl
private theorem exceptIO (e : IO.Error) (k : Unit → IO Unit) :
    ((throw e : IO Unit) >>= k) = throw e := rfl

private theorem ioassoc (x : IO α) (y : α → IO β) (z : β → IO γ) :
    ((x >>= y) >>= z) = (x >>= fun a => y a >>= z) := by
  funext w
  change EST.bind (EST.bind x y) z w = EST.bind x _ w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

private theorem iopure (x : α) (y : α → IO β) :
    ((pure x : IO α) >>= y) = y x := rfl

theorem pathCommit (a : FlagArgs) (opts : Options) (path : System.FilePath) (input : ByteArray)
    (p : ByteArray × ByteArray) :
    commitPrepared a opts path input (warningResult a input p) = writePath a opts path input p := by
  cases p with
  | mk out subject =>
    unfold warningResult commitPrepared writePath writeBytes
    dsimp only
    by_cases warn : (input != subject && (a.pathValue "--set-rpath").isSome) = true
    all_goals simp [warn, ioassoc, iobind_if, iopure, exceptIO]


theorem noWarningCommit (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (src out : ByteArray) :
    commitPrepared a opts path src (out,none) = writeBytes a opts path src out := by
  unfold commitPrepared writeBytes
  dsimp only
  split <;> try rfl
  all_goals simp only [bind_pure_comp, id_map, bind_pure]

end PreparedReview
