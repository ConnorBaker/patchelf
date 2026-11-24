import Editor.Dynamic
import Editor.ResolutionNote
import Editor.ResolutionSearch
open Editor ResolutionNote ResolutionSearch
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let some names ← IO.ofExcept (Dynamic.namedNames? src) | throw (IO.userError "missing named names")
    let before ← IO.ofExcept (inspect src)
    let ((_,ps),(_,ss)) ← IO.ofExcept (Header.readDirectory src)
    let note := ps.find? fun q => q.kind == 4 && covered ps q && q.extent == q.file.len &&
      q.alignment ≤ 4 && (scan (Header.format src) (q.file.bytes src) 4).2 == q.file.len
    let some desc := (resolve (m:=Id) (fun _ => true) (fun _ => false) names).toOption
      | throw (IO.userError "no deferred descriptor")
    let mapped ← note.mapM fun p => do
      let origins ← IO.ofExcept (mappedNotes src ps p)
      return (origins.length,origins.all (· == p.file.bytes src))
    IO.println s!"{file}: ELF={src.size}, cache absent {before == ⟨none,[]⟩}, fresh-pair {before == ⟨some (some desc),[desc]⟩}, relative {((SearchPath.components ((names.findRev? (·.1 == 29)).map Prod.snd |>.getD .empty) true).all (·[0]? != some 47))}, desc {desc.toList}, SHT={ss.size}, PHT={ps.size}, retained NOTE={mapped}"
