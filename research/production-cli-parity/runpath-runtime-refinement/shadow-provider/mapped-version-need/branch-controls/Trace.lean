import Patchelf.Elf.NeededReplacement
open Patchelf.Elf Patchelf.Elf.NeededReplacement
def stat (r : Except String α) : String :=
  match r with | .ok _ => "ok" | .error why => why
def main (args : List String) : IO Unit := do
  let dest::files := args | throw (IO.userError "need destination and sources")
  let dest := System.FilePath.mk dest
  let pairs := [("libchoice.so".toUTF8,"other.so".toUTF8)]
  for file in files do
    let src ← IO.FS.readBinFile file
    let name := (System.FilePath.mk file).fileName.getD "input"
    let roles := fun (bytes : ByteArray) => do
      let v ← ClassView.view bytes
      let rows ← MappedRequirements.roles v bytes
      pure (rows.map fun (es : List MappedRequirements.Entry) => es.map fun (e : MappedRequirements.Entry) => (e.site.word.pos,e.provider.data,e.requirement))
    IO.println (repr (name,roles src))
    let stages : List (String × Except String ByteArray) :=
      [("stored",foreignStored src pairs),("fitted",ClassView.replaceSlot src "other.so".toUTF8 false 4096 (some "libchoice.so".toUTF8)),
       ("actual",foreignReplace src pairs 4096)]
    for (label,stage) in stages do
      IO.println (repr (name,label,stat stage))
      if let .ok data := stage then
        let fix := MappedRequirements.repair src data pairs
        IO.println (repr (label,stat (retainForeignOperands src data),stat (checkForeignNames src data pairs),stat fix,fix.toOption.map (· == data),stat (finishForeign src data pairs),roles data))
        IO.FS.writeBinFile (dest / (name++"-"++label)) data
        if let .ok after := fix then IO.FS.writeBinFile (dest / (name++"-"++label++"-repair")) after
