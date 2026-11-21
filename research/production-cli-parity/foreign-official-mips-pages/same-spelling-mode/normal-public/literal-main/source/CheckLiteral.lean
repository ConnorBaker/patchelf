import LiteralMain
open ModeCommand ModeCommand.Literal
private def exercise : IO Unit := do
 let some base ← IO.getEnv "MODE_INPUT" | throw (IO.userError "MODE_INPUT")
 let some stage ← IO.getEnv "MODE_OUTPUT" | throw (IO.userError "MODE_OUTPUT")
 for name in ["fixtures/free.elf","special/split-order"] do
  let file := base++"/"++name
  let src ← IO.FS.readBinFile file
  for force in [false,true] do
   let text := "/nonexistent"
   let dest := stage++"/"++(name.splitOn "/").getLast!++toString force
   let out ← IO.ofExcept (verifiedFile src text.toUTF8 force)
   IO.FS.writeBinFile dest out.val
   let .files a ← Patchelf.CLI.parseFlagArgs (argv text dest file force) {} true
     | throw (IO.userError "unexpected parser branch")
   unless a.files == #[file] && a.pathValue "--set-rpath" == some text.toUTF8 &&
     a.value "--output" == some dest && a.has "--force-rpath" == force do
     throw (IO.userError "parsed request mismatch")
#eval exercise
