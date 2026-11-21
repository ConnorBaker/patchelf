import ExactPlan
import ProjectChangedFile
import BindingTarget
open Patchelf.Elf ClassView StoredNeeded NeededReplacement MappedRequirements
open NeededReplacement.Feasibility MixedStorage VersionWord.Joint
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "../versym"
  let t := "$ORIGIN/a".toUTF8
  let names := [("libchoice.so".toUTF8,"VER_2".toUTF8)]
  let o ← IO.ofExcept (owner src)
  for keep in [false,true] do
    let p ← IO.ofExcept (inputs src t names o.source keep)
    let x := p.left[0]!; let y := p.right[0]!
    let paths := x++y; let sites := projected p src paths
    let ks := sites.toList.map fun z => PathIndex.choose sites .empty z p.m.goals
    IO.println s!"{keep}: {p.left.length}×{p.right.length}, {[x,y].map fun w => w.map (·.1.pos)}, {ks}"
    let codes := ks.filterMap id
    let some ⟨ws,_⟩ := exactPlan src t names o.source keep codes | IO.println "NO EXACT"; continue
    if h : Licensed src ws [] then
      match whole src ws o h with
      | .error msg => IO.println msg
      | .ok m =>
        let get := fun (s : Source) ps => match Mixed.atOrdinal s ps 0 1 with
          | some (.imported _) => "imported"
          | some (.exact i _) => s!"exact {i}"
          | none => "none"
        IO.println s!"initial {get o.source names} final {get m.target []} proposed output matches expected: {emit src ws == (← IO.FS.readBinFile "../expected")}"
