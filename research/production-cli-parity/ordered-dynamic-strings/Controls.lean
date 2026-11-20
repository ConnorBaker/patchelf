import Patchelf.Elf.ClassSoname
import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf Patchelf.Elf.ClassView

def oldRequest (rows : Array (Nat × ByteArray)) (text : ByteArray) :=
  if ((rows.filter (fun r => r.1 == 14)).back?).isNone then #[(14,text)] ++ rows
  else rows.mapIdx fun i r =>
    if r.1 == 14 && (rows.extract (i+1) rows.size).all (fun r => r.1 != 14)
    then (14,text) else r

def arrays : Nat → List (Array (Nat × ByteArray))
  | 0 => [#[]]
  | n+1 => (arrays n).flatMap fun prev => [(1,"x".toUTF8),(14,{}),(14,"old".toUTF8),(15,{}),(29,"q".toUTF8)].map prev.push

def main (args : List String) : IO Unit := do
  let [sonameDir,runpathDir] := args | throw (IO.userError "expected SONAME and RUNPATH fixture directories")
  let mut count := 0
  for depth in [:6] do
    for rows in arrays depth do
      unless sonameMeaning rows == ((rows.filter (fun r => r.1 == 14)).back?).map Prod.snd do
        throw (IO.userError "meaning differs")
      for text in [ByteArray.empty,"new".toUTF8] do
        unless sonameRequest rows text == oldRequest rows text do throw (IO.userError "request differs")
        count := count+1
  IO.println s!"{count} ordered empty/duplicate/retained request comparisons"
  for arch in ["arm","s390x"] do
    for (label,text) in [("identity","libz.so.1"),("short","z.so"),("long","libz-0123456789abcdef.so.1"),("stored","libc.so.6"),("empty",""),("absent","z.so"),("absent-empty","")] do
      let base := sonameDir ++ "/" ++ arch ++ "-" ++ label
      let src ← IO.FS.readBinFile (base ++ "-source.so")
      let oracle ← IO.FS.readBinFile (base ++ "-lean.so")
      let before ← IO.ofExcept ((← IO.ofExcept (view src)).stringRoles src)
      let out ← IO.ofExcept (setClassSoname src text.toUTF8 4096 false)
      let after ← IO.ofExcept ((← IO.ofExcept (view out)).stringRoles out)
      unless out == oracle && after == before.map (oldRequest · text.toUTF8) do throw (IO.userError base)
      IO.println s!"{arch}/{label} identical bytes and both elected observations"
  for (name,text) in [("apt-stored-libc.so.6","libc.so.6"),("bluetooth-stored-bc.so.6","bc.so.6"),("bluetooth-stored-libc.so.6","libc.so.6")] do
    let path := runpathDir ++ "/" ++ name
    let src ← IO.FS.readBinFile (path ++ "/source")
    let oracle ← IO.FS.readBinFile (path ++ "/candidate-set")
    let (rows,names) ← IO.ofExcept (StoredRunpath.observe src)
    let out ← IO.ofExcept (setClassPath src text.toUTF8 false none 4096 false)
    let (rows',names') ← IO.ofExcept (StoredRunpath.observe out)
    unless out == oracle && rows' == rows.push (29,text.toUTF8) && names == names' do throw (IO.userError name)
    IO.println s!"{name} identical bytes, fresh trailing row, {names.size} retained symbol names"
