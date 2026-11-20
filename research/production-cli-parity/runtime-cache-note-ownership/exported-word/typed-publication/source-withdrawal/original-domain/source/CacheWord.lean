import CacheWordCore
import CacheWatch
namespace Patchelf.Research.CacheWord
open Elf Elf.ClassView Patchelf.CLI
structure Keys where
  old : ByteArray
  live : ByteArray
def occurs (file key : ByteArray) : Bool :=
  (List.range (file.size+1)).any fun i => i+32 ≤ file.size && file.extract i (i+32) == key
/-- Original reference ownership is shared by the distinct cache preparations. -/
def keySource (src : ByteArray) (n : RuntimeCacheNote) (k : Keys) : Except String Unit := do
  need (k.old.size == 32 && k.live.size == 32 && k.old != k.live &&
    occurs (n.descriptor.bytes src) k.old && occurs src k.live) "expected designated source references"
  need ((List.range (src.size+1)).all fun i =>
    i+32 > src.size || src.extract i (i+32) != k.old ||
      (n.descriptor.pos ≤ i && i+32 ≤ n.descriptor.pos+n.descriptor.len))
    "obsolete key has another original occurrence"

structure Plan (src : ByteArray) (qs : Apps.Request) where
  n : RuntimeCacheNote
  watch : Apps.Reading
  roles : PathNameSource
  notes : RoleNotes
  originalRead : Apps.observe src qs = .ok watch
  preparedRead : Apps.observe (StoredNeeded.emit src (erase n)) qs = .ok watch
def plan (src : ByteArray) (qs : Apps.Request) (keys : Option Keys) : Except String (Plan src qs) := do
  need (!qs.isEmpty) "an explicit monitored application read is required"
  let n ← note src
  let ⟨o,⟨read,same⟩⟩ ← Apps.qualifyWords src (erase n) qs
  need (o.any fun (_,xs) => xs.any (·.overlaps n.record)) "monitored read does not share the cache record"
  if let some k := keys then
    keySource src n k
  let some roles ← pathNameSource src | throw "no registered original path"
  let notes ← roleNotes src
  let expected := notes.map fun (pg,uses) => (pg,uses.map (List.map (List.map inactiveMeaning)))
  return ⟨n,Apps.sampled src o,roles,expected,by rw [Apps.observe,read]; rfl,same⟩
def args (text : ByteArray) (file dest : String) : FlagArgs :=
  { values := [("--output",.inl dest),("--set-rpath",.inr text)], files := #[file] }
def check (src out text : ByteArray) (qs : Apps.Request) (keys : Option Keys) (p : Plan src qs) :
    Except String Unit := do
  need (← inactive out) "published cache remains active"
  need ((← roleNotes out) == p.notes) "published NOTE roles differ from the selected deactivation"
  need ((← Apps.observe out qs) == p.watch) "published application word changed"
  let _ ← PathOccurrences.check src p.roles text false out
  if let some k := keys then
    need (!occurs out k.old && occurs out k.live) "published Nix references differ"
def publish (file dest : System.FilePath) (text : ByteArray) (qs : Apps.Request)
    (keys : Option Keys := none) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let p ← IO.ofExcept (plan src qs keys)
  let a := args text file.toString dest.toString
  let opts : Options := {outputPath := some dest}
  let prepared := StoredNeeded.emit src (erase p.n)
  let out ← preferredPathOutput a opts prepared
  IO.ofExcept (check src out text qs keys p)
  unless (lowerExecHeaders src out 4096).isNone do throw <| IO.userError "additional header placement outside this profile"
  unless (← IO.ofExcept (retainStartupTable src out none)) == out do
    throw <| IO.userError "additional startup placement outside this profile"
  publishPathOrNeeded a opts file src out
end Patchelf.Research.CacheWord
