import Prefix
import WorldGeometry
open Patchelf Elf ClassView StoredNeeded I386Insertion Fields.Columns
namespace I386Image
structure Model where
  src : ByteArray
  ws : Words
  cut : Nat
  advance : Nat
  move : Move
  format : Format

namespace Model
variable (p : Model)
abbrev size := p.src.size+p.advance
abbrev out := placed p.src p.ws p.cut p.advance p.move
abbrev datum (size : Nat) := sparse p.src p.ws ⟨0,size⟩
abbrev row := rowAt p.src p.ws p.cut p.advance p.format
abbrev h := p.row p.format.header 0
abbrev ph (i : Nat) := p.row p.format.program (p.h .phoff+i*p.h .phentsize)
abbrev sh (i : Nat) := p.row p.format.sectionTable (p.h .shoff+i*p.h .shentsize)
abbrev v := metadata p.format p.h p.ph p.sh
abbrev support := RowFits p.src.size p.cut p.advance p.move
structure Frame : Prop where
  install : SpliceFit p.src.size p.cut p.advance p.move
  prefixSize : 8≤p.cut
  prefixWindow : Window p.cut p.advance p.move ⟨0,8⟩
  encoding : identify (p.datum 8)=.ok p.format
  header : p.support p.format.header 0
  fits : HeaderFits p.format p.size p.h
  programs : ∀ i : Fin (p.h .phnum), p.support p.format.program (p.h .phoff+i.val*p.h .phentsize)
  sections : ∀ i : Fin (p.h .shnum), p.support p.format.sectionTable (p.h .shoff+i.val*p.h .shentsize)
  bounds : ∀ i : Fin (p.h .shnum), p.sh i .kind=8 ∨ p.sh i .offset+p.sh i .fileSize≤p.size
  names : Names p.v.sections (p.h .shstrndx)

theorem identBytes (g : p.Frame) : p.out.extract 0 8=p.datum 8 := by
  have fit := g.install.cutFits
  have eight := g.prefixSize
  have room : 0+8 ≤ p.src.size := by omega
  have w := projected p.src p.ws g.install ⟨0,8⟩ room g.prefixWindow
  simpa [Span.bytes,physical,show 0<p.cut by omega,datum,sparse,show 8≤p.src.size by omega] using w

theorem parsed (g : p.Frame) : view p.out=.ok p.v := by
  apply view_columns
  · rw [←identify_prefix (src:=p.out) (n:=8) (by decide),p.identBytes g]; exact g.encoding
  · exact rowAt_eq _ _ g.install g.header
  · rw [placed_size _ _ g.install]; exact g.fits
  · intro i hi; exact rowAt_eq _ _ g.install (g.programs ⟨i,hi⟩)
  · intro i hi; exact rowAt_eq _ _ g.install (g.sections ⟨i,hi⟩)
  · intro i hi; rw [placed_size _ _ g.install]; exact g.bounds ⟨i,hi⟩
  · exact g.names

theorem program (g : p.Frame) (i : Nat) (hi : i<p.v.segments.size) :
    p.v.format.field p.out p.v.format.program (p.v.phBase i)=p.ph i := by
  have bound : i<p.h .phnum := by simpa [v,metadata,tabulate] using hi
  change p.format.field p.out p.format.program (p.h .phoff+i*p.format.program.size)=_
  rw [←g.fits.ph]
  exact rowAt_eq _ _ g.install (g.programs ⟨i,bound⟩)

theorem linux (g : p.Frame) (machine : p.h .machine=3) (width : p.format.wide=false)
    (endian : p.format.msb=false) (os : (p.datum 8)[7]?=some 0 ∨ (p.datum 8)[7]?=some 3) :
    p.v.linuxI386 p.out=true := by
  have abi : p.out[7]?=(p.datum 8)[7]? := by
    rw [←p.identBytes g]; exact (original_prefix_byte (by decide)).symm
  have header := rowAt_eq (f:=p.format) p.src p.ws g.install g.header
  change p.format.field p.out p.format.header 0=p.h at header
  unfold View.linuxI386
  change (!p.format.wide && !p.format.msb && p.format.field p.out p.format.header 0 .machine==3 &&
    (p.out[7]?==some 0 || p.out[7]?==some 3))=true
  rcases os with h|h <;> simp [width,endian,header,machine,abi,h]
end Model
end I386Image
#print axioms I386Image.Model.parsed
