import ActualMapped
import FreeCell
open Patchelf CLI Elf ClassView StoredNeeded MappedPathSet SourceWindow

def runCases (args : List String) : IO Unit := do
  let [name,text,hash,va,mask] := args | throw (IO.userError "SOURCE TEXT KEY VA MASK")
  let src ← IO.FS.readBinFile name
  let text := text.toUTF8
  let key := hash.toUTF8
  let va := va.toNat!
  let mask := mask.toNat!.toUInt8
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no path")
  let p ← IO.ofExcept (prepare src s 29 true text.isEmpty)
  let some (_,ws) ← IO.ofExcept (planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads) |
    throw (IO.userError "no stored spelling")
  let (v,ls) ← IO.ofExcept (mapped src)
  let a ← IO.ofExcept (v.runtimeOrigin (some ls) src (va-31) 63)
  let pos := a.pos+31
  let output := emit src ws
  let j : Fin output.size ← if h : pos < output.size then pure ⟨pos,h⟩ else throw (IO.userError "site beyond file")
  let alt := preferred output key j src[pos]! mask
  let tags := [("template",ws)] ++ (alt.toList.map fun b => ("cleanup-"++toString b,(cell pos b)::ws))
  let some section_ := s.view.sections.find? (·.kind==11) | throw (IO.userError "no symbols")
  let tab := section_.file
  let row := tab.pos+s.view.format.symbol.size
  let mut schedule := tags
  if name.endsWith "last31.so" && mask==191 then
    schedule := schedule ++ [("st-size",cell (row+16) 7 :: ws),("st-name",cell row (src[row]!+1) :: ws)]
  for (kind,words) in schedule do
    let start ← IO.monoNanosNow
    let resource : Except String (List Nat) := do
      let os ← activeWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both
      let mut groups := []
      for (_,origins) in os do
        for (ls,o) in origins do
          let z ← StoredMapped.actual src words text v ls o
          groups := z.val.2.symbols.size :: groups
      return groups.reverse
    IO.println s!"{kind} mapped={reprStr resource} ns={(← IO.monoNanosNow)-start} wholeSymbolTable={decide (Licensed src words [tab])}"
    let start ← IO.monoMsNow
    let out := emit src words
    let direct := (pathNameSource out).map (fun o => o.any (fun (t : PathNameSource) => normalize t.meaning == setMeaning s.meaning text false))
    IO.println s!"{kind} direct={reprStr direct} ms={(← IO.monoMsNow)-start} bytes={out.size}"
    let registered := kind.startsWith "cleanup"
    let args : FlagArgs := {values:=[("--set-rpath",.inr text)],files:=#[name]}
    let opts : Options := {consumers:=if registered then observers va mask key else []}
    match pathOrNeededBytes args opts src out with
    | .error e => IO.println s!"{kind} prepared=error {e}"
    | .ok (b,warn) =>
      if let some dir ← IO.getEnv "PATH_ROLE_OUTPUTS" then
        IO.FS.writeBinFile (System.FilePath.mk dir / s!"{(System.FilePath.mk name).fileName.get!}-{mask}-{kind}") b
      IO.println s!"{kind} prepared=ok exact={b==out} witnessBytes={warn==some out}"

#eval show IO Unit from do
  let some a ← IO.getEnv "ROLE_CASE" | throw (IO.userError "missing ROLE_CASE")
  runCases (a.splitOn "|")
