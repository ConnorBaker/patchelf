import ValidatedFirst
open Patchelf Elf Encoder ClassView CLI PackageRpath.Publication

private def verdict {α : Type} : Except String α → String
  | .ok _ => "ok"
  | .error why => why

def main (args : List String) : IO Unit := do
  let [file,output,expWire,expOS] := args | throw (IO.userError "input output wireVerdict osVerdict")
  let src ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let raw := "$ORIGIN/../lib".toUTF8
  let ⟨t,_⟩ ← IO.ofExcept (StoredPolicy.originalTable src raw e)
  let out := encodeBody t
  let .ok (.bytes actual) := replaceMultiplePathsBytes {forceRpath:=true} src e raw
    | throw (IO.userError "ordinary growing construction refused")
  unless actual==out do throw (IO.userError "ordinary and selected bytes differ")
  let actualWire := (validateBytes out).isOk
  let srcWire := verdict (LayoutValidity.fromTable t)
  let srcOS := verdict (LayoutOS.qualify src t)
  let joined := verdict (LayoutValidity.fromOriginal src raw e)
  let actualOS := (osPathPayloads src).toOption.bind fun xs => (osPathPayloads out).toOption.map (xs==·)
  unless actualWire && srcWire==expWire && srcOS==expOS && actualOS==some (expOS=="ok") &&
      joined==(if srcOS=="ok" then srcWire else srcOS) do
    throw (IO.userError s!"unexpected verdicts {actualWire} {srcWire} | {srcOS} | {joined} | {actualOS}")
  IO.FS.writeBinFile output actual
  IO.println s!"wire={srcWire}; os={srcOS}; joint={joined}; actual validate={actualWire}; actual OS={actualOS}; same ordinary bytes={out==actual}; n={out.size}"
