import WatchChoice
import StoredWatch
namespace Patchelf.Research.Apps
open Elf Elf.ClassView Elf.StoredNeeded

def original (src : ByteArray) (qs : Request) (text : ByteArray) (count : Nat) :
    Except String (PLift (∃ out source before, pathNameSource src = .ok (some source) ∧
      MappedPathSet.stored src source 29 text = .ok out ∧ readWatch src qs = .ok before ∧
      readWatch out qs = .ok before)) := do
  let ⟨s?,acquired⟩ ← marked (pathNameSource src)
  let ⟨s,h⟩ ← stored s?
  let ⟨(p,picked),ready⟩ ← StoredPathSource.qualify src s 29 text false count
  let ⟨o,read⟩ ← marked (origins src qs)
  let ⟨license⟩ ← Soname.demand (Licensed src (StoredPathSource.writes p picked) (o.flatMap Prod.snd)) "watch intersects assignment"
  return ⟨by
    obtain ⟨out,changed,preserved⟩ := stored_observe ready read license
    have before : observe src qs = .ok (sampled src o) := by simp [observe,read,Functor.map,Except.map]
    by_cases empty : qs.isEmpty
    · exact ⟨out,s,[],acquired.trans (congrArg Except.ok h),changed,
        by simp [readWatch,elected,empty,sampled,Functor.map,Except.map],
        by simp [readWatch,elected,empty,sampled,Functor.map,Except.map]⟩
    · exact ⟨out,s,sampled src o,acquired.trans (congrArg Except.ok h),changed,
        by simpa [readWatch,elected,empty,observe] using before,
        by simpa [readWatch,elected,empty,observe] using preserved⟩⟩
end Patchelf.Research.Apps
