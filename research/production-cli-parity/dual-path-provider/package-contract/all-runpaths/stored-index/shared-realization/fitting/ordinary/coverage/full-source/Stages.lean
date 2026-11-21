import CertifiedFile

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet
open PackageRpath PackageRpath.Ordinary CanonicalFitting

private def status (r : Except String α) : String :=
  match r with | .ok _ => "accepted" | .error e => e

private def stages (src text : ByteArray) : Except String (List String) := do
  let pe ← (parse src).mapError reprStr
  let ⟨s,_⟩ ← select opts src text pe.elf
  let some roles ← pathNameSource src | throw "no original path roles"
  let trailer := FileTrailer.split src pe.elf
  let holes := trailer.holes.filter (FileTrailer.hasData src)
  let owned := do
    let ⟨(),_,_,r⟩ ← Action.original src
    Fitting.ownership r text
  return [status (Payload.original src), status owned, status (OrdinaryRetained.selected s src text),
    status (OrdinaryValidity.selected s src text),status (fileFacts src pe roles),
    toString holes.size,toString (supported roles),toString (bounded roles),
    status ((validateBytes src).mapError reprStr)]

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile ⟨path⟩
    let result ← IO.ofExcept (stages src "$ORIGIN/../lib".toUTF8)
    IO.println (String.intercalate "\t" (path :: result))
