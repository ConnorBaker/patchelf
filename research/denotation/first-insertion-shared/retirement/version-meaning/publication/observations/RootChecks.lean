import RootPath
open Editor Header BoundedRoot
private def checks : IO Unit := do
  let src ← IO.FS.readBinFile "vexe-lld"
  let req := (← IO.FS.readFile "request").toUTF8
  let root ← IO.ofExcept (original src)
  for (file,should) in [("vexe-lld",false),("callback-edited",true),("upstream-edited",false)] do
    let b ← IO.FS.readBinFile file
    let val ← IO.ofExcept (read (.source b) root)
    unless val == (if should then .name req else .absent) do throw (IO.userError ("wrong original-root path on "++file))
    IO.println s!"{file} {root} bounded={should}"
  let base ← IO.FS.readBinFile "callback-edited"
  let noNul : Writes := [(68104,ByteArray.mk #[138,1])]
  let justNul : Writes := [(68104,ByteArray.mk #[139,1])]
  let bad ← IO.ofExcept (read (View.schedule base noNul) root)
  unless bad == .missingBound do throw (IO.userError "bounded terminator outside STRSZ")
  unless (changed src base justNul req).isSome && (changed src base noNul req).isNone do
    throw (IO.userError "wrong eligibility at terminator")
#eval checks
