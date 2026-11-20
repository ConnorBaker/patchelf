import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [src,dir] := args | throw (IO.userError "source and directory required")
  let raw := "$ORIGIN/new".toUTF8
  let bytes ← IO.FS.readBinFile src
  let .files a ← parseFlagArgs ["--set-rpath","$ORIGIN/new","--output",dir++"/pub",src] {} | throw (IO.userError "args")
  let opts : Options := {outputPath := some (System.FilePath.mk (dir++"/pub"))}
  let some roles ← IO.ofExcept (pathNameSource bytes) | throw (IO.userError "roles")
  let basis ← IO.ofExcept (PathOccurrences.evidence bytes raw false)
  let write := fun page : Option Nat => setClassPath bytes raw false none (page.getD 4096) false
  let save := fun (k : String) (o : Except String ByteArray) => do
    match o with
    | .error why => IO.println (k++" error "++why); return none
    | .ok out =>
      IO.FS.writeBinFile (dir++"/"++k++".so") out
      IO.println (k++" ok"); return some out
  let probe := fun (k : String) (o : Except String ByteArray) => do
    if let some result ← save k o then
      let _ ← save (k++"_checked") (PathOccurrences.check bytes roles raw false result)
      if let some fixed ← save (k++"_fixed") (PathVersionPlacement.repair bytes roles result (PathOccurrences.check bytes roles raw false)) then
        try publishPathOrNeeded a opts src bytes fixed; IO.println (k++"_publish ok")
        catch e => IO.println (k++"_publish error "++toString e)
  probe "stored" (MappedPathSet.stored bytes roles 29 raw)
  probe "shortened" (MappedPathSet.shortened bytes roles raw false)
  if let .ok out := MappedPathSet.stored bytes roles 29 raw then
    probe "stored_cleaned" (MappedPathSet.cleanup bytes roles out)
  if let .ok out := MappedPathSet.shortened bytes roles raw false then
    probe "shortened_cleaned" (MappedPathSet.cleanup bytes roles out)
  try probe "preferred" (.ok (← ordinaryPathOutput a opts bytes true))
  catch e => IO.println ("preferred error "++toString e)
  probe "class" (write none)
  probe "place" (basis.place bytes raw false none write)
  try probe "typed" (.ok (← ordinaryPathOutput a opts bytes false))
  catch e => IO.println ("typed error "++toString e)
