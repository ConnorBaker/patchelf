import PublishedSet
import Slot
open Editor Editor.Header Editor.Dynamic

def inspect (args : List String) : IO Unit := do
  let [label,source,dest,text,force] := args | throw (IO.userError "expected label, source, destination, target and force")
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile dest
  let req := setSearchPath (force == "true") text.toUTF8
  let raw ← IO.ofExcept (edit src req)
  let linked ← IO.ofExcept (read raw)
  let named ← IO.ofExcept (printPath? raw)
  let tag := if force == "true" then 15 else 29
  unless linked.lookup tag == some text.toUTF8 do throw (IO.userError "raw edit missed the selected tagged name")
  let s := Wheel.withWrites src req fun _ ws _ _ _ _ => some ws
  unless s.isSome == !label.startsWith "shared-" do throw (IO.userError "unexpected exact-source admission")
  if let some ws := s then
    unless emit src ws == raw do throw (IO.userError "qualified writes differ from ordinary raw edit")
  let refused := label.startsWith "refuse-"
  let spelling := if refused then "x" ++ (text.drop 1).toString else text
  unless (raw == out) == !refused && named == some spelling.toUTF8 do throw (IO.userError "public named boundary differs")
  if refused then IO.FS.writeBinFile (dest ++ ".raw") raw
  if force == "true" then
    IO.println s!"{label} rawExact={s.isSome} bare-SET-file=outside-mode"
  else
    let registered := (Fit.qualify src text).toOption
    unless registered.isSome == (label.startsWith "fit-" || label.startsWith "grow-" || label.startsWith "agree-") do
      throw (IO.userError s!"unexpected registered file admission {registered.isSome}")
    if let some selected := registered then
      unless selected.val == out do throw (IO.userError "registered selection differs from the file written")
    let qualified := PublishedSet.fromSource src text
    unless qualified.isSome == (!refused && label != "identity-runpath") do throw (IO.userError "unexpected public source admission")
    match qualified with
    | none => IO.println s!"{label} rawExact={s.isSome} registered={registered.isSome} bare-SET-file=false"
    | some q =>
      unless raw == out do throw (IO.userError "file source admitted a refused result")
      let mid := emit src q.firstWrites
      let differences := (List.range (min mid.size out.size)).countP fun i => mid[i]! != out[i]!
      unless (differences > 0) == label.startsWith "shared-" do throw (IO.userError "unexpected ordinary stage selection")
      let code ← IO.ofExcept (Editor.Section.namedEntry mid ".text".toUTF8)
      let originalCode ← IO.ofExcept (Editor.Section.namedEntry src ".text".toUTF8)
      unless originalCode.file == code.file && q.areas.contains code.file && code.file.len > 0 &&
          code.file.stop ≤ src.size && preserves src [code.file] q.firstWrites && code.file.bytes out == code.file.bytes src do
        throw (IO.userError "original code-section rights or bytes differ")
      unless q.areas.all (fun a => a.stop > mid.size || a.bytes out == a.bytes mid) do
        throw (IO.userError "published bytes differ on a certified area")
      IO.println s!"{label} rawExact={s.isSome} registered={registered.isSome} bare-SET-file=true firstWrites={q.firstWrites.length} areas={q.areas.length} stageDifferences={differences}"

#eval show IO Unit from do
  let some input ← IO.getEnv "ELF_PATH_CASE" | throw (IO.userError "ELF_PATH_CASE missing")
  inspect (input.splitOn "|")
