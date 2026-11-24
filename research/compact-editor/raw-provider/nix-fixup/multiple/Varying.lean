import NixPackage
open Editor.SearchPath Recorded
#eval show IO Unit from do
  let some root ← IO.getEnv "VARYING_ROOT" | throw (IO.userError "package root")
  let fst := (root ++ "/first").toUTF8
  let snd := (root ++ "/later").toUTF8
  let last := (root ++ "/dead").toUTF8
  let name := "libbz2.so.1.0".toUTF8
  let old := append (append fst snd) last
  let needs := [name,name,"libc.so.6".toUTF8,"ld-linux-aarch64.so.1".toUTF8]
  let varying (p : ByteArray) : StateM Bool Bool := fun supplied =>
    (if p == fst.push 47 ++ name then supplied else p == snd.push 47 ++ name, supplied || p == fst.push 47 ++ name)
  let (out, used, qs) := answerM varying false old needs []
  unless used && out == append fst snd && qs.length == 9 do throw (IO.userError "advanced result")
  let src ← IO.FS.readBinFile (root ++ "/source")
  let out ← IO.FS.readBinFile (root ++ "/bzip")
  match NixFixup.construct src varying false with
  | none => throw (IO.userError "file qualifier declined")
  | some ⟨plan,_,_⟩ =>
    unless plan.assignment.bytes == out && (← IO.ofExcept (Editor.Dynamic.printPath? out)) == some (append fst snd) do
      throw (IO.userError "emitted file or fresh reading differs")
    IO.println "public file certificate matches every byte"
  for stable in [false,true] do
    let (candidate, calls) := answer (fun p => if p == fst.push 47 ++ name then stable else p == snd.push 47 ++ name) old needs []
    unless candidate == (if stable then fst else snd) && calls != qs do throw (IO.userError "stable ablation")
  for (p,b) in qs do IO.println (toString b ++ " " ++ String.fromUTF8! p)
