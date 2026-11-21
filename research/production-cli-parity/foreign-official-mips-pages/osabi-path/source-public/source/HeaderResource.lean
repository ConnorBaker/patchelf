import HeaderView
import ModeObjectRows
open Patchelf Elf ClassView StoredNeeded
namespace OsAbiCheck
set_option maxHeartbeats 1000000
attribute [local irreducible] Format.field

structure Resource (src : ByteArray) (code : UInt8) where
  r : ModeVirtual.HeaderSource src []
  fit : 7<src.size
  identity : Licensed src (words code) [⟨0,7⟩]
  programs : Licensed src (words code) [⟨r.h .phoff,r.h .phnum*r.h .phentsize⟩]
  sections : Licensed src (words code) [⟨r.h .shoff,r.h .shnum*r.h .shentsize⟩]

def resource (src : ByteArray) (code : UInt8) : Except String (Resource src code) := do
 let r ← ModeVirtual.header src []
 if fit : 7<src.size then
  if ident : Licensed src (words code) [⟨0,7⟩] then
   if ph : Licensed src (words code) [⟨r.h .phoff,r.h .phnum*r.h .phentsize⟩] then
    if sh : Licensed src (words code) [⟨r.h .shoff,r.h .shnum*r.h .shentsize⟩] then
     return ⟨r,fit,ident,ph,sh⟩
 throw "OSABI conflicts with original table acquisition"

def Resource.v (c : Resource src code) := c.r.model

theorem Resource.seen (c : Resource src code) : view src=.ok c.v := c.r.source

theorem Resource.fresh (c : Resource src code) : view (src.set! 7 code)=.ok c.v :=
 (header_view c.r code c.fit c.identity c.programs c.sections).trans c.seen

theorem Resource.section_fields (c : Resource src code) (i : Nat)
    (valid : c.v.sections[i]?.isSome=true) :
    c.v.format.field (src.set! 7 code) c.v.format.sectionTable (c.v.shBase i)=
      c.v.format.field src c.v.format.sectionTable (c.v.shBase i) := by
 have bound : i<c.r.h .shnum := by
  simpa [Resource.v,ModeVirtual.HeaderSource.model,Fields.Columns.metadata,Fields.Columns.tabulate] using valid
 change c.r.f.field (src.set! 7 code) c.r.f.sectionTable (c.r.h .shoff+i*c.r.f.sectionTable.size)=
   c.r.f.field src c.r.f.sectionTable (c.r.h .shoff+i*c.r.f.sectionTable.size)
 rw [←c.r.fits.sh,←emit_header src code c.fit]
 exact ModeVirtual.table_fields c.r.f c.r.f.sectionTable _ _ _ c.sections c.r.fits.sht c.r.fits.sh i bound

def locations (c : Resource src code) : Except String (PLift
    (objectLocations c.v (src.set! 7 code)=objectLocations c.v src)) := do
 let v := c.v
 let f := v.format
 let cells (t : ClassView.Section) (j : Nat) := ModeObjects.symSlots.map fun k => f.symbol.locate k (t.file.pos+j*f.symbol.size)
 if tables : ∀ i : Fin v.sections.size, let t:=v.sections[i]; t.kind=2 ∨ t.kind=11 →
     ∀ j : Fin (t.file.len/f.symbol.size), Licensed src (words code) (cells t j) then
  return ⟨by
   apply ModeObjects.objectLocations_eq false v src (src.set! 7 code) (by rw [←emit_header src code c.fit]; exact emit_size)
     (2^32) false (fun _ _=>false) (fun _ _=>false)
   · exact c.section_fields
   · intro t i mem kind j lt k hk
     have el := Array.mem_zipIdx' mem
     have keep : Licensed src (words code) (cells t j) := by
      rw [el.2] at kind lt ⊢
      exact tables ⟨i,el.1⟩ kind ⟨j,lt⟩
     let area := f.symbol.locate k (t.file.pos+j*f.symbol.size)
     have cell : area∈cells t j := List.mem_map_of_mem hk
     rw [←emit_header src code c.fit]
     unfold Format.field
     change f.read _ area.pos area.len = f.read _ area.pos area.len
     exact area.read_congr (emit_read keep cell) (keep.2 area cell).1 emit_size f _ _ (Nat.le_refl _) (Nat.le_refl _)
   · intros; rfl⟩
 throw "OSABI conflicts with original object metadata"

end OsAbiCheck
#print axioms OsAbiCheck.locations

namespace OsAbiCheck
attribute [local irreducible] Format.field

theorem Resource.program_fields (c : Resource src code) (i : Nat) (valid : i<c.v.segments.size) :
    c.v.format.field (src.set! 7 code) c.v.format.program (c.v.phBase i)=
      c.v.format.field src c.v.format.program (c.v.phBase i) := by
 have bound : i<c.r.h .phnum := by
  simpa [Resource.v,ModeVirtual.HeaderSource.model,Fields.Columns.metadata,Fields.Columns.tabulate] using valid
 change c.r.f.field (src.set! 7 code) c.r.f.program (c.r.h .phoff+i*c.r.f.program.size)=
   c.r.f.field src c.r.f.program (c.r.h .phoff+i*c.r.f.program.size)
 rw [←c.r.fits.ph,←emit_header src code c.fit]
 exact ModeVirtual.table_fields c.r.f c.r.f.program _ _ _ c.programs c.r.fits.pht c.r.fits.ph i bound
end OsAbiCheck
