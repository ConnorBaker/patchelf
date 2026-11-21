import Frame
import Headers
import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView StoredNeeded
namespace ModeVirtual

theorem fields (src : ByteArray) (ws : Words) (area : Span)
    (kept : Licensed src ws [area]) (fit : area.pos+area.len ≤ src.size)
    (f : Format) (schema : Schema) (base : Nat)
    (lo : area.pos ≤ base) (hi : base+schema.size ≤ area.pos+area.len) :
    f.field (emit src ws) schema base = f.field src schema base := by
  funext slot
  have bounds := schema.locate_bounds base slot
  exact area.read_congr (emit_read kept (by simp)) fit emit_size f _ _ (by omega) (by omega)

structure HeaderSource (src : ByteArray) (ws : Words) where
  f : Format
  encoding : identify src=.ok f
  h : Slot → Nat
  header : f.field src f.header 0=h
  fits : Fields.Columns.HeaderFits f src.size h
  names : Fields.Columns.Names (Fields.Columns.metadata f h
    (fun i => f.field src f.program (h .phoff+i*h .phentsize))
    (fun i => f.field src f.sectionTable (h .shoff+i*h .shentsize))).sections (h .shstrndx)
  inside : ∀ i<h .shnum,
    let row := f.field src f.sectionTable (h .shoff+i*h .shentsize)
    row .kind=8 ∨ row .offset+row .fileSize≤src.size
  identity : Licensed src ws [⟨0,7⟩]
  headerKeep : Licensed src ws [⟨0,f.header.size⟩]
  programKeep : Licensed src ws [⟨h .phoff,h .phnum*h .phentsize⟩]
  sectionKeep : Licensed src ws [⟨h .shoff,h .shnum*h .shentsize⟩]

private theorem identify_same (src : ByteArray) (ws : Words)
    (kept : Licensed src ws [⟨0,7⟩]) (fit : 7≤src.size) : identify (emit src ws)=identify src := by
  have same := emit_read kept (by simp : (⟨0,7⟩:Span)∈[⟨0,7⟩])
  have magic : (emit src ws).extract 0 4=src.extract 0 4 := by
    have z := congrArg (fun b : ByteArray => b.extract 0 4) same
    simpa [Span.bytes,ByteArray.extract_extract] using z
  have point (i : Nat) (hi : i<7) := (Span.mk 0 7).byte_congr same fit emit_size i hi
  unfold identify
  rw [magic,point 4 (by omega),point 5 (by omega),point 6 (by omega)]

theorem view_same (r : HeaderSource src ws) : view (emit src ws)=view src := by
  let prog := fun i => r.f.field src r.f.program (r.h .phoff+i*r.h .phentsize)
  let sec := fun i => r.f.field src r.f.sectionTable (r.h .shoff+i*r.h .shentsize)
  have seven : 7 ≤ r.f.header.size := by
    cases h : r.f.wide <;> simp [Format.header,h,Schema.size,Format.word]
  have encoded : identify (emit src ws)=.ok r.f :=
    (identify_same src ws r.identity (by have := r.fits.sizeFit; omega)).trans r.encoding
  have header := fields src ws ⟨0,r.f.header.size⟩ r.headerKeep (by simpa using r.fits.sizeFit) r.f r.f.header 0 (by simp) (by simp)
  have ph (i : Nat) (hi : i<r.h .phnum) :=
    fields src ws ⟨r.h .phoff,r.h .phnum*r.h .phentsize⟩ r.programKeep r.fits.pht r.f r.f.program
      (r.h .phoff+i*r.h .phentsize) (by change r.h .phoff ≤ r.h .phoff+i*r.h .phentsize; omega) (by
        change r.h .phoff+i*r.h .phentsize+r.f.program.size ≤ r.h .phoff+r.h .phnum*r.h .phentsize
        rw [←r.fits.ph]
        have z := Nat.mul_le_mul_right (r.h .phentsize) (Nat.succ_le_of_lt hi)
        simp only [Nat.succ_mul] at z
        omega)
  have sh (i : Nat) (hi : i<r.h .shnum) :=
    fields src ws ⟨r.h .shoff,r.h .shnum*r.h .shentsize⟩ r.sectionKeep r.fits.sht r.f r.f.sectionTable
      (r.h .shoff+i*r.h .shentsize) (by change r.h .shoff ≤ r.h .shoff+i*r.h .shentsize; omega) (by
        change r.h .shoff+i*r.h .shentsize+r.f.sectionTable.size ≤ r.h .shoff+r.h .shnum*r.h .shentsize
        rw [←r.fits.sh]
        have z := Nat.mul_le_mul_right (r.h .shentsize) (Nat.succ_le_of_lt hi)
        simp only [Nat.succ_mul] at z
        omega)
  have target := Fields.Columns.view_columns (emit src ws) r.f r.h prog sec encoded
    (header.trans r.header) (by simpa only [emit_size] using r.fits) ph sh
    (by simpa only [emit_size] using r.inside) r.names
  have source := Fields.Columns.view_columns src r.f r.h prog sec r.encoding r.header r.fits
    (fun _ _ => rfl) (fun _ _ => rfl) r.inside r.names
  exact target.trans source.symm
def HeaderSource.model (r : HeaderSource src ws) :=
  Fields.Columns.metadata r.f r.h
    (fun i => r.f.field src r.f.program (r.h .phoff+i*r.h .phentsize))
    (fun i => r.f.field src r.f.sectionTable (r.h .shoff+i*r.h .shentsize))

theorem HeaderSource.source (r : HeaderSource src ws) : view src=.ok r.model :=
  Fields.Columns.view_columns src r.f r.h _ _ r.encoding r.header r.fits
    (fun _ _ => rfl) (fun _ _ => rfl) r.inside r.names

theorem HeaderSource.programs (r : HeaderSource src ws) (selected : view src=.ok v)
    (i : Nat) (hi : i<v.segments.size) :
    v.format.field (emit src ws) v.format.program (v.phBase i)=
      v.format.field src v.format.program (v.phBase i) := by
  have same : v=r.model := Except.ok.inj (selected.symm.trans r.source)
  subst v
  have bound : i<r.h .phnum := by
    simpa [HeaderSource.model,Fields.Columns.metadata,Fields.Columns.tabulate] using hi
  change r.f.field (emit src ws) r.f.program (r.h .phoff+i*r.f.program.size)=
    r.f.field src r.f.program (r.h .phoff+i*r.f.program.size)
  rw [←r.fits.ph]
  apply fields src ws ⟨r.h .phoff,r.h .phnum*r.h .phentsize⟩ r.programKeep r.fits.pht
  · change r.h .phoff ≤ r.h .phoff+i*r.h .phentsize; omega
  · change r.h .phoff+i*r.h .phentsize+r.f.program.size≤r.h .phoff+r.h .phnum*r.h .phentsize
    rw [←r.fits.ph]
    have z := Nat.mul_le_mul_right (r.h .phentsize) (Nat.succ_le_of_lt bound)
    simp only [Nat.succ_mul] at z
    omega

end ModeVirtual
#print axioms ModeVirtual.view_same
