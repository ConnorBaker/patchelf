import Prepared
import BareRoute
open Patchelf Elf ClassView CLI MappedPathSet BareRunpath OrdinaryImage
def main (xs : List String) : IO Unit := do
  let [file,word,dest] := xs | throw (IO.userError "source operand destination")
  let src ← IO.FS.readBinFile file
  let raw := word.toUTF8
  let .ok p := classify src raw dest file | throw (IO.userError "outside original domain")
  let s := p.result.cut.roles
  let a := args raw dest file
  let o : Options := {outputPath:=some ⟨dest⟩}
  let pe := p.result.cut.parsed
  let pref ← (preferredPathOutput a o src).toBaseIO
  let ordinary ← (ordinaryPathBody a o src false pe).toBaseIO
  let offered := BareRunpath.offered src raw
  let prepared := fun out => (pathOrNeededBytes a o src out).toOption.map Prod.fst
  let goal := setMeaning s.meaning raw false
  let known := p.result.final.clean
  IO.println s!"original-changed={normalize s.meaning != goal} preferred={pref.toOption.bind prepared |>.map ByteArray.size} offered={offered.bind prepared |>.map ByteArray.size} ordinary={ordinary.toOption.bind prepared |>.map ByteArray.size} last={known.size}"
  IO.FS.writeBinFile (dest++".later") known
  let _ ← flagFile a o ⟨file⟩
  let issued ← IO.FS.readBinFile dest
  for (kind,file) in [("issued",issued),("separate",known)] do
    let some t ← IO.ofExcept (pathNameSource file) | throw (IO.userError "no role")
    let old ← IO.ofExcept (initialObjectsAt src s)
    let new ← IO.ofExcept (initialObjectsAt file t)
    let os₁ ← IO.ofExcept (osPathPayloads src)
    let os₂ ← IO.ofExcept (osPathPayloads file)
    IO.println s!"{kind} samePreferred={pref.toOption.bind prepared == some file} exactLast={file == known} request={normalize t.meaning == goal} version={(PathVersionNeeds.check src s file t).isOk} objects={(retainObjectValues src file old new).isOk} os={os₁ == os₂} policies={policies s == policies t} relocations={(retainRuntimeRelocations src file).isOk} exactObjects={old == new} valid={(validateBytes file).isOk}"
