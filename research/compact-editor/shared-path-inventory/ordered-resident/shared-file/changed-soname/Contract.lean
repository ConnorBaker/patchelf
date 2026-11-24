import SonameFile
import Lean
open Lean in
run_meta do
  for c in [``OrderedNames.sonameFile, ``OrderedNames.Publishes, ``OrderedNames.report, ``CommandLaw.singleQuiet] do
    let info ← getConstInfo c
    let typ ← IO.Process.run {cmd := "sha256sum"} (some s!"{repr info.type}")
    let body ← IO.Process.run {cmd := "sha256sum"} (some s!"{repr info.value?}")
    IO.println s!"{c} type={typ.trimAscii} definition={body.trimAscii} axioms={← collectAxioms c}"
