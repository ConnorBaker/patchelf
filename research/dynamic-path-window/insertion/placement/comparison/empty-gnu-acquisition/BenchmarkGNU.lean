import SelectedHash
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SelectedHash
def main (args : List String) : IO Unit := do
  let src := Buffer.ofByteArray (← IO.FS.readBinFile args[0]!)
  let image ← IO.ofExcept (SharedDocument.decode src)
  let table ← IO.ofExcept (SelectedSymbols.select src image)
  let start ← IO.monoMsNow
  match readGNU table.count src image with
  | .error message => IO.println s!"error={message}"
  | .ok payload => IO.println s!"read={payload.isSome}"
  let finish ← IO.monoMsNow
  IO.println s!"milliseconds={finish-start}"
