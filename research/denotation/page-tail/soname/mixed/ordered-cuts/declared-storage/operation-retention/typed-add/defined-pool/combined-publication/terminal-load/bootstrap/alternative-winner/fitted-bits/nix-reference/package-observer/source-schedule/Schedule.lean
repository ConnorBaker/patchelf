import Patchelf.Elf.MappedPathSet
import Infix
open Patchelf.Elf Patchelf.Elf.ClassView
namespace SourceWindow

/-- All non-operand bytes are determined by the original elected path-index assignments. -/
def choose (src text key : ByteArray) (site : Fin src.size) (mask : UInt8) : Except String (Option ByteArray) := do
  let some roles ← pathNameSource src | throw "no elected path"
  let p ← MappedPathSet.prepare src roles 29 true text.isEmpty
  let some (_,ws) ← planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads
    | throw "no stored path assignment"
  let file := StoredNeeded.emit src ws
  let cursor : Fin file.size := ⟨site, by simp [file]⟩
  return (FileByte.solve file.data key.data cursor src[site] mask).map (file.set cursor)

theorem fromResources (rolesRead : pathNameSource src = .ok (some roles))
    (plan : MappedPathSet.prepare src roles 29 true text.isEmpty = .ok p)
    (resources : PathIndex.Resources p.format src text p.sites (fun _ => true) picked p.fixed p.reads)
    (site : Fin src.size) (mask : UInt8) (key : ByteArray) :
    let file := StoredNeeded.emit src (PathIndex.words p.format picked ++ p.fixed)
    let cursor : Fin file.size := ⟨site, by simp [file]⟩
    choose src text key site mask = .ok ((FileByte.solve file.data key.data cursor src[site] mask).map (file.set cursor)) := by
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
  change ((FileByte.solve file.data key.data cursor src[site] mask).map (file.set cursor)).isSome = true ↔ _
  simpa only [Option.isSome_map] using FileByte.feasible file key cursor src[site] mask

end SourceWindow
#print axioms SourceWindow.available
