import Caller
import AcquireWindow
open Patchelf.CLI SourceWindow

def exercise (name : String) (va : Nat) (mask : UInt8) : IO Unit := do
  let src := "cases/" ++ name ++ ".so"
  let dest := s!"{name}-{va}-{mask}.out"
  IO.FS.writeBinFile dest "previous".toUTF8
  let text := "$ORIGIN/new"
  let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
  let original ← IO.FS.readBinFile src
  let gate := (certified original text.toUTF8 key va mask).toOption.map Subtype.val
  let complete ← IO.ofExcept (Within.proposal original text.toUTF8 key va mask)
  unless complete == gate do throw (IO.userError "full qualified bytes differ")
  let unchecked ← IO.ofExcept (SourceWindow.proposal original text.toUTF8 key va mask)
  IO.println s!"{name}-{va}-{mask} options inside={complete.isSome} certified={gate.isSome} prior-proposal={unchecked.isSome}"
  let rc ← runFlags ["--set-rpath",text,"--output",dest,src] true
    (fun _ => observers va mask key)
    (fun _ => some (fun src requested => Within.proposal src requested key va mask))
  let oldDest := dest ++ ".prior"
  IO.FS.writeBinFile oldDest "previous".toUTF8
  let before ← runFlags ["--set-rpath",text,"--output",oldDest,src] true
    (fun _ => observers va mask key)
    (fun _ => some (fun src requested => SourceWindow.proposal src requested key va mask))
  let output ← IO.FS.readBinFile dest
  unless rc == before && output == (← IO.FS.readBinFile oldDest) do throw (IO.userError "ordinary callers differ")
  IO.println s!"matchesAlternative={complete == some output}"
  if rc != 0 && (← IO.FS.readBinFile dest) != "previous".toUTF8 then throw (IO.userError "destination changed after refusal")
  IO.println s!"ordinary={rc}"

#eval show IO Unit from do
  for (name,va,mask) in [("overlap",482,127),("separated",482,127),("overlap",482,191),
    ("separated",482,191),("overlap",482,255),("separated",482,255),("overlap",482,0),
    ("separated",482,0),("header",56,0),("header",58,0),("header",130857,0),("header",130890,0)] do
    exercise name va mask
