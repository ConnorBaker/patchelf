import SourceOffer
import ResidentName
import Batteries.Tactic.OpenPrivate

open Editor Header Dynamic
open private offer from SourceOffer
open private image sourcePages Image.ps Image.strtab Image.load from Editor.Dynamic

def main (args : List String) : IO Unit := do
  let [path, debugOut, nameOut, kind] := args | throw (IO.userError "expected original, outputs and pool spelling")
  let src ← IO.FS.readBinFile path
  let some ⟨q,_⟩ := offer src 0 | throw (IO.userError "missing source cut")
  let rows := q.xs ++ q.ys
  unless (Header.check src).isOk && q.xs.isEmpty && !rows.any (·.1 == 21) &&
      (prefixPermission src q.table.2 q.site.table.2 q.site.entry rows [(21,0)]
        (prefixPayload src q.site.entry rows [(21,0)] q.xs.length) none q.xs.length).isOk do
    throw (IO.userError "missing header, head, absence or DEBUG permission")
  IO.println s!"head cut; {rows.length} stopped rows; absent DEBUG; permitted"
  IO.FS.writeBinFile debugOut (q.output (21,0))
  let .ok pool := Section.site src ".dynstr".toUTF8
    | if kind == "renamed" then IO.println "no named .dynstr owner"; return
      else throw (IO.userError "missing .dynstr")
  let target := "lib".toUTF8
  let content := pool.entry.file.bytes src
  let some index := (List.range content.size).find? (fun i => (StringPool.lookup content i).toOption == some target)
    | throw (IO.userError "missing resident spelling")
  let start := (q.pre++q.left).size
  let stop := start+(q.suffix++q.spare).size
  let apart := fun (a : Area) => a.stop ≤ start || stop ≤ a.pos
  unless kind == "named" && !q.ys.any (·.1 == 29) && apart pool.names && apart pool.entry.file &&
      decide (index < 256^(format src).width) do throw (IO.userError "missing resident-name premises")
  let v ← IO.ofExcept (image src)
  let worlds := some (sourcePages (Image.ps v) (some (Image.strtab v,(Image.load v).info)))
  unless (prefixSite src worlds true).toOption == some (q.site,q.table) &&
      (prefixPermission src q.table.2 q.site.table.2 q.site.entry rows [(29,index)]
        (prefixPayload src q.site.entry rows [(29,index)] q.xs.length) worlds q.xs.length).isOk do
    throw (IO.userError "named selector or projected pool permission")
  let predicted := q.output (29,index)
  let reads := fun b => (runpathRows b).toOption.map fun xs => xs.map Except.toOption
  unless reads src == some [] && reads predicted == some [some target] do
    throw (IO.userError "unexpected name observation")
  IO.FS.writeBinFile nameOut predicted
  IO.println s!"resident lib at {index}; elected original and predicted names"
