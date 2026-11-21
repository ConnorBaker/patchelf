import ObjectWindows
import SourceRights
import SourcePayload
open Patchelf Elf CLI ClassView I386Image CacheProgram CacheRights FixedOrigin.OS
namespace PrefixFamily

private def noteKey (f : Span → Span) (a : RuntimeNoteArea) :=
  (a.segment,(f a.area).pos,(f a.area).len,a.alignment,a.sharedOrigin)
structure NoteWindows (p : Model) (src : ByteArray) where
  old : Directory
  dir : Directory
  rs : List Span
  oldRead : ∃ hs,(tables src.size).run src=.ok (old,hs)
  fields : (tables p.size).readWith p.window=.ok (dir,rs)
  a : ClassView.Section
  b : ClassView.Section
  original : old.1.sections[old.1.names]?=some a
  selected : dir.1.sections[dir.1.names]?=some b
  names : dir.1.names=old.1.names ∧ dir.1.sections.map ClassView.Section.name=old.1.sections.map ClassView.Section.name ∧
    a.kind=3 ∧ b.kind=3 ∧ a.file.pos=(p.oldWindow b.file).pos ∧ a.file.len=b.file.len ∧ p.window b.file=a.file.bytes src
  absent : ((old.1.sections.map ClassView.Section.name).any fun i => (StringTable.mk (a.file.bytes src)).lookup i == some ".note.nixos.ldcache".toUTF8)=false
  before : List RuntimeNoteArea
  after : List RuntimeNoteArea
  roles : runtimeNoteAreas old.1 src.size old.2.1=.ok before ∧ runtimeNoteAreas dir.1 p.size dir.2.1=.ok after
  order : before.map (noteKey id)=after.map (noteKey p.oldWindow) ∧ old.1.format.wide=dir.1.format.wide ∧ old.1.format.msb=dir.1.format.msb
  windows : ∀ w∈rs++b.file::after.map RuntimeNoteArea.area, p.Aperture w
  retained : ∀ s∈before, let bytes := s.area.bytes src
    p.window (I386Object.moved p s.area)=bytes ∧ bytes.size=s.area.len ∧ s.alignment≥4 ∧
    headers old.1.format bytes bytes (fun n => (n+s.alignment-1)/s.alignment*s.alignment) 0 (bytes.size/12+1)=true

open Lean in
local macro "cachePrivate" n:ident : term => pure (mkIdent (mkPrivateNameCore `SourceRights (`CacheRights ++ n.getId)))

private theorem some_section {α} {r : Option α} {v : α} (h : r=some v) : (cachePrivate selected) r=.ok ⟨v,h⟩ := by cases h; rfl

theorem cache_at (p : Model) (f : p.Frame) (r : NoteWindows p src) :
    ∃ x, CacheRights.admit src p f=.ok x := by
  obtain ⟨hs,old⟩ := r.oldRead
  have kept (s : RuntimeNoteArea) (hs : s∈r.before) := r.retained s hs
  have windows : ∀ s∈r.before, let bs := s.area.bytes src; let now := p.window (I386Object.moved p s.area)
    now.size=bs.size ∧ now.size=s.area.len ∧ s.alignment≥4 ∧ headers r.old.1.format bs now
      (fun n => (n+s.alignment-1)/s.alignment*s.alignment) 0 (bs.size/12+1)=true := by
    intro s h; dsimp only; rw [(kept s h).1]; exact ⟨rfl,(kept s h).2⟩
  unfold CacheRights.admit
  simp only [read_ok old,read_ok r.fields,some_section r.original,some_section r.selected,bind,Except.bind,read_ok r.roles.1,read_ok r.roles.2]
  erw [granted r.names,granted r.absent,granted r.order,granted r.windows,granted windows]
  exact ⟨_,rfl⟩

def segmentKeys (ls : List Segment) (origin : Span → Span) :=
  (ls.filter included).map fun s => (s.kind,(origin s.file).pos,(origin s.file).len)
structure OSWindows (p : Model) (src : ByteArray) (v : View) : Prop where
  keys : segmentKeys v.segments.toList id=segmentKeys p.v.segments.toList p.oldWindow
  before : ∀ s∈v.segments.toList,included s=true → s.file.within src.size=true
  after : ∀ s∈p.v.segments.toList,included s=true → s.file.within p.size=true ∧ p.Aperture s.file ∧ p.window s.file=(p.oldWindow s.file).bytes src

theorem os_at (p : Model) (f : p.Frame) (seen : view src=.ok v) (r : OSWindows p src v) :
    ∃ x, p.osReads src f=.ok x := by
  unfold Model.osReads
  simp only [read_ok seen,bind,Except.bind]
  erw [granted r.keys,granted r.before,granted r.after]
  exact ⟨_,rfl⟩
end PrefixFamily
#print axioms PrefixFamily.cache_at
#print axioms PrefixFamily.os_at
