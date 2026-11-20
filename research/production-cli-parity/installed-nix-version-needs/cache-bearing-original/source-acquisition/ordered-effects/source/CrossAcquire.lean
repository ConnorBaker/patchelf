import CrossSemantics
import ReadSource
import PhysicalOwners
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open ResolutionCache ResolutionCache.Phases
open Patchelf.Research Soname
namespace CacheRoles

structure SourcePair (a : Ready src e) where
  before : PathNameSource
  after : PathNameSource
  oldRead : pathNameSource src = .ok (some before)
  newRead : pathNameSource (emit src a.x.val) = .ok (some after)
  oldView : before.view=a.old
  newView : after.view=a.v
  meaning : before.meaning=after.meaning
  policies : MappedPathSet.policies before=MappedPathSet.policies after

def crossSource (a : Ready src e) : Except String (SourcePair a) := do
  let v := a.old
  let u := a.v
  let ws := a.x.val
  let ⟨format⟩ ← demand (u.format=v.format) "cache erase changed format"
  let ⟨f,identified⟩ ← marked (identify (src.extract 0 16))
  let ⟨fmt⟩ ← demand (f.wide=v.format.wide ∧ f.msb=v.format.msb) "inconsistent original format"
  have fmtEq : f=v.format := by cases f; cases ef : v.format; simp_all
  let ⟨identLicense⟩ ← demand (Licensed src ws [⟨0,16⟩]) "changed ELF identity"
  let ⟨active⟩ ← demand (NameWalk.active v.format src=false) "inactive original name reader"
  let inactive := !(u.format.wide && !u.format.msb) || src.size<u.format.header.size ||
    Projection.field src ws u.format u.format.header 0 .machine != 183 ||
    Projection.field src ws u.format u.format.header 0 .kind != 3
  let ⟨targetActive⟩ ← demand (inactive=false) "inactive projected name reader"
  let ⟨hasOld⟩ ← demand (v.segments.any (·.kind == 2)=true) "no original DYNAMIC"
  let ⟨hasNew⟩ ← demand (u.segments.any (·.kind == 2)=true) "no projected DYNAMIC"
  let sections ← crossLinkedLists src ws v u format
  let ⟨oldWorlds,oldWorldRead⟩ ← marked (phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both)
  let ⟨newWorlds,newWorldRead⟩ ← marked (CacheRoles.worlds src ws u)
  let roles ← crossWorlds src ws a.valid v u oldWorlds newWorlds format
  let before : PathNameSource := ⟨v,sections.result.snd,sections.result.fst,roles.before⟩
  let after : PathNameSource := ⟨u,sections.result.snd,sections.result.fst,roles.after⟩
  have oldId : identify (src.extract 0 16)=.ok v.format := identified.trans (congrArg Except.ok fmtEq)
  have idOut : identify ((emit src ws).extract 0 16)=.ok u.format := by
    have frame := emit_read identLicense (s := ⟨0,16⟩) (by simp)
    change (emit src ws).extract 0 16=src.extract 0 16 at frame
    rw [frame,format]
    exact oldId
  have activeOut : NameWalk.active u.format (emit src ws)=false := by
    unfold NameWalk.active
    rw [emit_size,Projection.field_eq a.valid,Projection.field_eq a.valid]
    exact targetActive
  let same := semantics roles.same
  return ⟨before,after,
    readSource oldId active a.source hasOld (by simpa only [Array.forIn_toList] using sections.oldRead) oldWorldRead roles.oldRead,
    readSource idOut activeOut a.realize.2.1 hasNew (by simpa only [Array.forIn_toList] using sections.newRead)
      ((worlds_emitted a.valid u).trans newWorldRead) roles.newRead,
    rfl,rfl,same.1,same.2⟩
end CacheRoles
#print axioms CacheRoles.crossSource
