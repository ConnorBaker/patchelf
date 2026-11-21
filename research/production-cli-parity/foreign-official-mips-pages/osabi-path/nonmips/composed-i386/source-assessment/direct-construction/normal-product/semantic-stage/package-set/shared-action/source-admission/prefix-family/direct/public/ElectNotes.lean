import ElectObjects
import SourceRights
open Patchelf Elf CLI ClassView I386Image CacheProgram CacheRights FixedOrigin.OS
namespace PrefixFamily
private def keyAt (f : Span → Span) (a : RuntimeNoteArea) :=
  (a.segment,(f a.area).pos,(f a.area).len,a.alignment,a.sharedOrigin)

def noteWindows (p : Model) (src : ByteArray) : Except String (NoteWindows p src) := do
  let ⟨(old,hs),base⟩ ← getRead ((tables src.size).run src)
  let ⟨(dir,rs),fields⟩ ← getRead ((tables p.size).readWith p.window)
  let ⟨a,ag⟩ ← takeOpt old.1.sections[old.1.names]? "original shstr"
  let ⟨b,bg⟩ ← takeOpt dir.1.sections[dir.1.names]? "projected shstr"
  let ⟨names⟩ ← demand (dir.1.names=old.1.names ∧ dir.1.sections.map ClassView.Section.name=old.1.sections.map ClassView.Section.name ∧
    a.kind=3 ∧ b.kind=3 ∧ a.file.pos=(p.oldWindow b.file).pos ∧ a.file.len=b.file.len ∧ p.window b.file=a.file.bytes src) "name directory"
  let ⟨absent⟩ ← demand (((old.1.sections.map ClassView.Section.name).any fun i =>
    (StringTable.mk (a.file.bytes src)).lookup i == some ".note.nixos.ldcache".toUTF8)=false) "original symlink cache section"
  let ⟨before,r₀⟩ ← getRead (runtimeNoteAreas old.1 src.size old.2.1)
  let ⟨after,r₁⟩ ← getRead (runtimeNoteAreas dir.1 p.size dir.2.1)
  let ⟨order⟩ ← demand (before.map (keyAt id)=after.map (keyAt p.oldWindow) ∧ old.1.format.wide=dir.1.format.wide ∧ old.1.format.msb=dir.1.format.msb) "note directory"
  let ⟨wins⟩ ← demand (∀ w∈rs++b.file::after.map RuntimeNoteArea.area,p.Aperture w) "note windows"
  let ⟨kept⟩ ← demand (∀ s∈before, let bs := s.area.bytes src
    p.window (I386Object.moved p s.area)=bs ∧ bs.size=s.area.len ∧ s.alignment≥4 ∧
    headers old.1.format bs bs (fun n => (n+s.alignment-1)/s.alignment*s.alignment) 0 (bs.size/12+1)=true) "source note bytes"
  return ⟨old,dir,rs,⟨hs,base⟩,fields,a,b,ag,bg,names,absent,before,after,⟨r₀,r₁⟩,order,wins,kept⟩

def osWindows (p : Model) (src : ByteArray) (v : View) : Except String (PLift (OSWindows p src v)) := do
  let ⟨a,b,c⟩ ← demand (segmentKeys v.segments.toList id=segmentKeys p.v.segments.toList p.oldWindow ∧
    (∀ s∈v.segments.toList,included s=true → s.file.within src.size=true) ∧
    ∀ s∈p.v.segments.toList,included s=true → s.file.within p.size=true ∧ p.Aperture s.file ∧ p.window s.file=(p.oldWindow s.file).bytes src) "OS resource directory"
  return ⟨⟨a,b,c⟩⟩
end PrefixFamily
