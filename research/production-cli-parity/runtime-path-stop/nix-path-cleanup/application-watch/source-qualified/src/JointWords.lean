import ScrubWords
import RoleOutcome
namespace Patchelf.Research.JointWatch
open Elf Elf.ClassView Elf.StoredNeeded MappedPathSet Apps
abbrev Spelling := ByteArray × Span
structure Plan where
  indices : Words
  cleanup : Words
  protectedSpelling : List Span

def Plan.words (p : Plan) := p.indices ++ p.cleanup

/-- A fixed-layout realization. Runtime and section pool spans are separately acquired. -/
def plan (src : ByteArray) (s : PathNameSource) (qs : Request)
    (text : ByteArray) (force : Bool) : Except String Plan := do
  need (!text.isEmpty && !text.data.contains 0) "requires nonempty uncounted text"
  need (supported s && bounded s) "requires source-supported bounded spelling cleanup"
  let tag := if force then 15 else 29
  let p ← prepare src s tag true
  let some (_,writes) ← planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads
    | throw "requested path absent from an elected pool"
  let owner ← prepare src s tag false
  let watches ← elected src qs
  let mut reads := owner.reads ++ watches.flatMap Prod.snd
  let mut occurrences : List Spelling := []
  for (role,area) in ← pools src s do
    need ((paths role.strings).size == 1) "requires one old path per role"
    for field in spellingReads role.pool (text :: roleNames s role false) do
      reads := ⟨area.pos+field.pos,field.len⟩ :: reads
    for (k,i) in role.rows do
      if pathTag k then
        let some old := (StringTable.mk role.pool).lookup i | throw "source path is unreadable"
        occurrences := (old,⟨area.pos+i,old.size⟩) :: occurrences
  for r in s.linked do reads := r.extent :: reads
  for (_,roles) in s.worlds do
    for r in roles do
      let stride := s.view.format.dynamic.size
      for i in [:r.rows.size+1] do
        reads := (← s.view.runtimeOrigin (some r.layers) src (r.extent.pos+i*stride) stride) :: reads
  let scrub ← scrubWords src reads occurrences
  return ⟨writes,scrub,reads⟩
end Patchelf.Research.JointWatch
