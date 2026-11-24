import Connect
import PngPlacement
open Editor Header Dynamic CachedSource
def fromPng (src desc : ByteArray) : ReusedCache.Placement src desc := fun ps ss pt st m rs => do
  let body := ResolutionNote.encode (format src) desc
  let ⟨permit⟩ ← PngPlacement.resource src body.size ps ss [⟨0,(format src).headerSize⟩,pt,st] m rs
  return ⟨(524904,524904,PngPlacement.assignment src body),permit.choice body rfl⟩
#print axioms CachedSource.connect
#print axioms CachedSource.restricted
#print axioms CachedSource.flag
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "cached.so"
  let paths := (← IO.FS.readFile "initialpath").trimAscii.toString.splitOn ":"
  let [z,g] := paths | throw <| IO.userError "fixture RUNPATH"
  for (s,i) in [(g,0),(z,1)] do
    let present (p : ByteArray) := (p == z.toUTF8 ++ "/libz.so.1".toUTF8) ||
      (["libm.so.6","libc.so.6","ld-linux-aarch64.so.1"].any fun l => p == (g++"/"++l).toUTF8)
    let some pkg := connect (m:=Id) src s present () (fun _ => false) present fromPng | throw <| IO.userError "composed source"
    let calls := (Recorded.answer present pkg.removed.path (Wheel.selected pkg.removed.names 1) (SearchPath.components s.toUTF8)).2
    unless calls.length == 4 && calls.map Prod.snd == (if i == 0 then [false,true,true,true] else [true,false,false,false]) do
      throw <| IO.userError "initial provider trace"
    let some deferred := connect (m:=Id) src s present () (fun _ => true) present fromPng | throw <| IO.userError "deferred BUILD"
    unless deferred.shortened == pkg.shortened && deferred.desc != pkg.desc && deferred.final.out != pkg.final.out do
      throw <| IO.userError "separate later snapshot"
    unless (connect (m:=Id) src s (fun _ => false) () (fun _ => false) present fromPng).isNone do
      throw <| IO.userError "missing provider"
    unless pkg.target == s.toUTF8 && pkg.shortened == (← IO.FS.readBinFile s!"short{i}") &&
      pkg.final.out == (← IO.FS.readBinFile s!"end{i}") do throw <| IO.userError "publication bytes"
    IO.println s!"{s}: {pkg.removed.names.length} initial names → {pkg.roles.length} cache roles; descriptor {pkg.desc.size} bytes; output {pkg.final.out.size} bytes"
