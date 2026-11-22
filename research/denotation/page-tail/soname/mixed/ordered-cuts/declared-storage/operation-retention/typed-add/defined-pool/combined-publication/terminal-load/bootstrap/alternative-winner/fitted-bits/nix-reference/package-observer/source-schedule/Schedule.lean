import Patchelf.Elf.MappedPathSet
import Infix
open Patchelf.Elf Patchelf.Elf.ClassView
namespace SourceWindow

/-- Keep an already admissible template byte. Compute the full window restrictions only once. -/
def preferred (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) : Option UInt8 :=
  let banned := FileByte.restrictions file.data key.data i
  let accepts := fun b => (b &&& mask == old &&& mask) && !banned.any (FileByte.forbids b)
  if accepts file[i] then some file[i] else FileByte.bytes.find? accepts

theorem preferredSound (file key : ByteArray) (i : Fin file.size) (old mask b : UInt8)
    (h : preferred file key i old mask = some b) :
    b &&& mask = old &&& mask ∧ FileByte.contains (file.set i b).data key.data = false := by
  simp only [preferred] at h
  split at h
  · rename_i ok
    cases h
    simpa only [Bool.and_eq_true,beq_iff_eq,FileByte.exactRestrictions,Bool.not_eq_true'] using ok
  · exact FileByte.admitted _ _ _ _ _ _ h

theorem preferredDomain (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :
    (preferred file key i old mask).isSome = (FileByte.solve file.data key.data i old mask).isSome := by
  simp only [preferred,FileByte.solve]
  split
  · symm
    rw [List.isSome_find?]
    apply List.any_eq_true.2
    exact ⟨file[i],List.mem_map.mpr ⟨file[i].toFin,List.mem_finRange _,rfl⟩,by assumption⟩
  · rfl

/-- All non-operand bytes are determined by the original elected path-index assignments. -/
def choose (src text key : ByteArray) (site : Fin src.size) (mask : UInt8) : Except String (Option ByteArray) := do
  let some roles ← pathNameSource src | throw "no elected path"
  let p ← MappedPathSet.prepare src roles 29 true text.isEmpty
  let some (_,ws) ← planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads
    | throw "no stored path assignment"
  let file := StoredNeeded.emit src ws
  let cursor : Fin file.size := ⟨site, by simp [file]⟩
  return (preferred file key cursor src[site] mask).map (file.set cursor)

theorem fromResources (rolesRead : pathNameSource src = .ok (some roles))
    (plan : MappedPathSet.prepare src roles 29 true text.isEmpty = .ok p)
    (resources : PathIndex.Resources p.format src text p.sites (fun _ => true) picked p.fixed p.reads)
    (site : Fin src.size) (mask : UInt8) (key : ByteArray) :
    let file := StoredNeeded.emit src (PathIndex.words p.format picked ++ p.fixed)
    let cursor : Fin file.size := ⟨site, by simp [file]⟩
    choose src text key site mask = .ok ((preferred file key cursor src[site] mask).map (file.set cursor)) := by
  simp [choose,rolesRead,plan,planPathIndices_useful resources,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem available (rolesRead : pathNameSource src = .ok (some roles))
    (plan : MappedPathSet.prepare src roles 29 true text.isEmpty = .ok p)
    (resources : PathIndex.Resources p.format src text p.sites (fun _ => true) picked p.fixed p.reads)
    (site : Fin src.size) (mask : UInt8) (key : ByteArray) :
    let file := StoredNeeded.emit src (PathIndex.words p.format picked ++ p.fixed)
    let cursor : Fin file.size := ⟨site, by simp [file]⟩
    (choose src text key site mask).toOption.join.isSome = true ↔
      ∃ b, b &&& mask = src[site] &&& mask ∧ ¬ key.data.toList <:+: (file.set cursor b).data.toList := by
  intro file cursor
  rw [fromResources rolesRead plan resources]
  change ((preferred file key cursor src[site] mask).map (file.set cursor)).isSome = true ↔ _
  simp only [Option.isSome_map,preferredDomain]
  exact FileByte.feasible file key cursor src[site] mask

end SourceWindow
#print axioms SourceWindow.available
