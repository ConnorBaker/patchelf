import Editor.SearchPath
import ElfTheory.CacheBuild
import ElfTheory.Addition
import ElfTheory.CachedReplacement

namespace CachedPath
open Editor Editor.Header Editor.ResolutionNote ElfTheory

/-- Remove the named packet and its suffix in each declared NOTE carrier.
    A segment containing just that packet disappears. Other payload bytes,
    including padding, have the same meaning on each modeled page size. -/
def withoutCache (src : ByteArray) : Option NoteState := do
  let ⟨some (some desc),[runtime]⟩ ← (inspect src).toOption | none
  guard (runtime == desc)
  let some cache ← (Section.named? src sectionName).toOption | none
  let (ss,ps) ← ((carriers src.size pure).run.run src).toOption
  guard (ss.count cache.file == 1 && cache.file.bytes src == encode (format src) desc)
  let retained ← ps.mapM fun (p,worlds) => do
    let front (n pos : Nat) := Area.mk pos n
    if !p.overlaps cache.file then return some (p.bytes src, worlds.map (·.map (·.bytes src)))
    guard (p.covers cache.file && p.stop == cache.file.stop)
    let n := cache.file.pos-p.pos
    return if n == 0 then none else some ((front n p.pos).bytes src,
      worlds.map (·.map (fun a => (front n a.pos).bytes src)))
  return (some ⟨none,[]⟩,some ((ss.erase cache.file).map (·.bytes src),retained.reduceOption))

/-- Test the inverse image of the existing BUILD equation on two observed files. -/
def wasBuilt (src out : ByteArray) : Bool := Id.run do
  let original := state src
  let erased := state out
  let some ⟨some (some d),_⟩ := original.1 | return false
  let some (_,ps) := erased.2 | return false
  let packet := encode (format src) d
  return (List.range ps.length).any (fun i => CacheBuild.requested erased d packet i == some original)

/-- Coalesce changed original bytes into maximal runs. The caller separately
    requires equal file length. -/
def differences (src out : ByteArray) : List Area := Id.run do
  let mut spans := []
  let mut count := 0
  for i in [:src.size] do
    if src[i]? != out[i]? then count := count+1
    else if count > 0 then
      spans := ⟨i-count,count⟩ :: spans
      count := 0
  return if count == 0 then spans else ⟨src.size-count,count⟩ :: spans

/-- The final observations come from independently opening both files. -/
def retained (src out name : ByteArray) (force : Bool) : Option Unit := do
  let o ← Removal.original? src
  let f ← Removal.original? out
  let held ← Removal.subscribers? src o.root o.rows (differences src out)
  let role := Addition.pathSelection force
  let before ← role.read o
  guard (out.size == src.size && held.all (fun a => a.bytes out == a.bytes src) &&
    LoadMapping.agrees o.root.programs f.root.programs &&
    f.lines == o.lines && role.pathFrame o f.tables f.rows &&
    Removal.roleNames role.tag f.tables f.rows == some (before.map (fun ns => ns.dropLast ++ [name])))

def reads (src out name : ByteArray) (force : Bool) : Option Unit := do
  let target ← withoutCache src
  guard (target = state out)
  retained src out name force

/-- The path theorem transports the erased NOTE meaning to the actual result. -/
theorem remaining_notes {mid : ByteArray} (erased : withoutCache src = some (some ⟨none,[]⟩,(state mid).2))
    (path : Addition.PathReads mid out name force) : withoutCache src = some (state out) := by
  rw [path.notes]
  exact erased

/-- The second operation receives the file returned by the actual eraser. -/
def changed (src name : ByteArray) (force : Bool) :
    Option {out : ByteArray // reads src out name force = some ()} := do
  guard ((← Addition.agreedPath? src) != name)
  let (mid,_) ← (eraseWith (CachedReplacement.storage src) src).toOption
  let out ← Addition.setPath? mid name force
  if h : reads src out name force = some () then return ⟨out,h⟩ else none

/-- A fitting resource selects the exact second file. The erasure and final
    original-to-output retention obligations are explicit premises. -/
theorem from_fitting {slot : PathFitting.Slot mid name}
    (read : Addition.agreedPath? src = some old) (different : old ≠ name)
    (clear : (eraseWith (CachedReplacement.storage src) src).toOption = some (mid,held))
    (change : Addition.changesPath? mid name force = some true)
    (capacity : Addition.FittingSource force slot)
    (erased : withoutCache src = some (some ⟨none,[]⟩,(state mid).2))
    (other : retained src (emit mid slot.writes) name force = some ()) :
    ∃ proof, changed src name force = some ⟨emit mid slot.writes,proof⟩ := by
  obtain ⟨selected,⟨file,applied,path⟩,_⟩ := Addition.path_fitting_from_source change capacity
  cases Option.some.inj (selected.symm.trans applied)
  have notes := remaining_notes erased path
  have kept : reads src (emit mid slot.writes) name force = some () := by simp [reads,notes,other,guard]
  exact ⟨kept,by simp [changed,read,different,clear,selected,kept,guard]⟩

end CachedPath

def main (args : List String) : IO UInt32 := do
  let [input,output,arg,operation] := args | return 2
  let src ← IO.FS.readBinFile input
  if operation == "erased-notes" then
    let out ← IO.FS.readBinFile output
    return if CachedPath.withoutCache src == some (Editor.ResolutionNote.state out) then 0 else 1
  if operation == "fitting" then
    let some (mid,_) := (Editor.ResolutionNote.eraseWith (ElfTheory.CachedReplacement.storage src) src).toOption | return 1
    let some fit := ElfTheory.Addition.direct? mid arg.toUTF8 false | return 1
    let out ← IO.FS.readBinFile output
    return if Editor.Header.emit mid fit.val.writes == out then 0 else 1
  let some old := ElfTheory.Addition.agreedPath? src | return 1
  let name := if operation == "add" then Editor.SearchPath.append old arg.toUTF8 else arg.toUTF8
  let some ⟨out,_⟩ := CachedPath.changed src name (operation == "rpath") | return 1
  if (← IO.getEnv "ELF_COMPARE_BUILD") == some "1" then
    let carrierCount (b : ByteArray) := (Editor.ResolutionNote.state b).2.map (·.2.length)
    IO.println s!"inverse BUILD equation {CachedPath.wasBuilt src out}"
    IO.println s!"program-note count {carrierCount src} -> {carrierCount out}"
  IO.FS.writeBinFile output out
  return 0
