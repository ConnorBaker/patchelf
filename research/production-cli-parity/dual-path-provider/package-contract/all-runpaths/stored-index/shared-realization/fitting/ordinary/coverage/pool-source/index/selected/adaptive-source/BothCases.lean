import BothPolicies
open Patchelf Elf ClassView MappedPathSet PoolSource
def main (args : List String) : IO Unit := do
  let [source, output] := args | throw (IO.userError "SOURCE OUTPUT")
  let src ← IO.FS.readBinFile source
  let raw := "$ORIGIN/../lib".toUTF8
  let pe ← IO.ofExcept ((parse src).mapError (fun err => (ValidateFailure.parseFailed err).message))
  let ordinary := CLI.moveOrdinaryPool src pe.elf raw <|> CLI.moveOrdinaryPool src pe.elf raw true
  match Moved.Requested.choose src raw with
  | .error why =>
    match ordinary with
    | .ok _ => throw (IO.userError ("uncovered ordinary success: "++why))
    | .error err => IO.println s!"source refused {why}; ordinary refused {err}"
  | .ok ⟨r,_⟩ =>
    let actual ← IO.ofExcept ordinary
    unless r.move.clean==actual do throw (IO.userError "whole ordinary output differs")
    IO.FS.writeBinFile output actual
    IO.println s!"source and ordinary agree, adaptive={r.move.policy}, bytes={actual.size}"
