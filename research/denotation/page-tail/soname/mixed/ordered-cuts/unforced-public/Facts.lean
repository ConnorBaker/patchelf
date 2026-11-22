import Boundary
import SplitChoice
open Patchelf Elf CLI ClassView MappedPathSet BareRunpath

def main (xs : List String) : IO Unit := do
  let [file,operand] := xs | throw (IO.userError "file operand")
  let src ← IO.FS.readBinFile file
  let raw := operand.toUTF8
  let a := args raw "dest" file
  let o : Options := {outputPath := some "dest"}
  let pe ← ordinaryPathInput a src
  let part := (FileTrailer.split src pe.elf).body
  IO.println s!"actual source: class={src[4]?} little={src[5]?} kind={pe.elf.header.objType} movable={movablePath? a o src==some raw} hasTrailer={part != src}"
  for (label,b) in [("whole",src),("split",part)] do
    let .ok (some s) := pathNameSource b | throw (IO.userError "missing source")
    let ordinary ← IO.ofExcept (writing o (initial b pe) raw none)
    let .ok (some placed) := pathNameSource ordinary | throw (IO.userError "missing writer roles")
    let .ok goal := PathOccurrences.goal b s raw false | throw (IO.userError "missing goal")
    let ev := match PathOccurrences.evidence b raw false with | .ok (.registered (some _)) => true | _ => false
    let named := ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any (·.type == Layout.ShType.SHT_NOBITS)
    let nc := match ResolutionCache.cacheOwner b pe.elf with | .ok none => true | _ => false
    let stale := (checkedCandidate b s raw false b).isOk
    let rejected := (finishChecked b s raw false ordinary (some (PathOccurrences.repairVersion b s raw false))).isOk
    IO.println s!"{label} evidence={ev} single={!PathOccurrences.multiple s} plain={!raw.data.contains 0} namedNobits={named} originalSpellings={(Run.dynStrings pe.elf .runpath).isOk && (Run.dynStrings pe.elf .rpath).isOk} changed={normalize s.meaning != goal} cacheAbsent={nc} identityAccepted={stale} stored={(MappedPathSet.stored b s 29 raw).isOk} shorten={(spellingPlan b s raw false).isOk} writerBytes={ordinary.size} finishAccepted={rejected} equalWorlds={placed.worlds.map Prod.fst == s.worlds.map Prod.fst}"
