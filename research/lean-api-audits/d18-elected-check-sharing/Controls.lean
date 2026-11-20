import Occurrences
open Patchelf.Elf ClassView MappedPathSet CheckerSharing

def same : Except String ByteArray → Except String ByteArray → Bool
  | .ok a,.ok b => a == b
  | .error a,.error b => a == b
  | _,_ => false

def main (args : List String) : IO UInt32 := do
  let [inputRoot,outputRoot] := args | return 2
  let roots := inputRoot++"/"
  let outputs := outputRoot++"/"
  let mut count := 0
  let mut accepted := 0
  for shape in ["p0m0","p0m1","p1m0","p1m1"] do
    let src ← IO.FS.readBinFile (roots++shape++".so")
    let .ok (some roles) := pathNameSource src | throw (IO.userError "source election")
    for label in ["head","mid","same"] do
      let raw ← IO.FS.readBinFile (outputs++"operand-"++label)
      for force in [false,true] do
        let suffix := if force then "force" else "run"
        let out ← IO.FS.readBinFile (outputs++shape++"-raw-object-"++label++"-"++suffix++".so")
        for result in [src,out,⟨#[]⟩] do
          let a := checkRaw src roles raw force result
          let b := Reference.checkRaw src roles raw force result
          unless same a b do throw (IO.userError s!"raw difference {shape}/{label}/{force}")
          let c := Patchelf.CLI.PathOccurrences.check src roles raw force result
          let d := OccurrenceReference.check src roles raw force result
          unless same c d do throw (IO.userError s!"occurrence difference {shape}/{label}/{force}")
          count := count+1
          if a.isOk then accepted := accepted+1
          IO.println s!"{shape}/{label}/{force}/{result.size}: {repr (a.map fun _ => ())}; {repr (c.map fun _ => ())}"
  IO.println s!"PASS {count} paired inputs, {accepted} raw accepts"
  return 0
