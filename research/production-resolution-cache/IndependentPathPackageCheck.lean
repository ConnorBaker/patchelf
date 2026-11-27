import IndependentPathPrediction
import SharedPath

open Editor.Header IndependentNote

/-- Check the compiled full request at its output and compare the older common-width operation. -/
def main (args : List String) : IO Unit := do
  let srcPath :: output :: mode :: kind :: rest := args | throw (IO.userError "expected source, output, policy, result, offsets")
  let src ← IO.FS.readBinFile srcPath
  let policy : IndependentFile.Retirement ← match mode with
    | "named" => pure .named
    | "elected" => pure .elected
    | _ => throw (IO.userError mode)
  let extra ← rest.mapM fun v => do
    let some p := v.toNat? | throw (IO.userError v)
    pure (Area.mk p 1)
  let name := "$ORIGIN/z".toUTF8
  let out := (IndependentPath.set? src name false policy extra).map Subtype.val
  let predicted := IndependentPathPrediction.prediction src name false policy extra
  unless predicted == out do throw (IO.userError "original source predictions differ")
  let previous := (SharedPath.set? src name false policy extra).map Subtype.val
  unless out.isSome == (kind == "accept") do throw (IO.userError s!"unexpected admission {out.isSome}")
  if let some bytes := out then
    let some b := occurrences? src | throw (IO.userError "original")
    let some fresh := observe bytes | throw (IO.userError "independent reading")
    let want := IndependentFile.target b
    unless fresh.named == want.named && fresh.loaderByPage == want.loaderByPage &&
        fresh.carriers == want.carriers && extra.all (fun a => a.bytes src == a.bytes bytes) do
      throw (IO.userError "source target or retained subscribers differ")
    IO.FS.writeBinFile output bytes
  if let some older := previous then IO.FS.writeBinFile (output ++ ".common") older
  IO.println s!"{mode} accepted={out.isSome} commonWidth={previous.isSome} same={out == previous}"
