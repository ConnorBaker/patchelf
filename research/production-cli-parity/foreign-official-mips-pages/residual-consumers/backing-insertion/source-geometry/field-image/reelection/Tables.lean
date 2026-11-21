import Column
import Headers
open Patchelf Elf ClassView Fields
namespace Fields.Columns
def cols (p : PlacementImage) (es : List Assignment) (schema : Schema) (base : Nat) (k : Slot) :=
  readEdits p.staged p.format es (schema.locate k base)
abbrev hdr p es := cols p es p.format.header 0
abbrev progs (v : View) (p : PlacementImage) es (i : Nat) := cols p es p.format.program (v.phBase i)
abbrev secs (v : View) (p : PlacementImage) es (i : Nat) := cols p es p.format.sectionTable (v.shBase i)
abbrev projected v p es := metadata p.format (hdr p es) (progs v p es) (secs v p es)
def RecordAt (p : PlacementImage) (m : Move) (es : List Assignment) (schema : Schema) (old new_ : Nat) :=
  ∀ k, let q := schema.locate k old
       ScalarWindow p m es q ∧ schema.locate k new_=Surfaced p q

structure Geometry (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) : Prop where
  oldFormat : identify p.staged=.ok p.format
  ident : Frame p m es ⟨0,16⟩
  identPos : 0<p.cut
  header : RecordAt p m es p.format.header 0 0
  fits : HeaderFits p.format (p.staged.size+p.advance) (hdr p es)
  ph : ∀ i : Fin (hdr p es .phnum), RecordAt p m es p.format.program (v.phBase i) (hdr p es .phoff+i.val*hdr p es .phentsize)
  sh : ∀ i : Fin (hdr p es .shnum), RecordAt p m es p.format.sectionTable (v.shBase i) (hdr p es .shoff+i.val*hdr p es .shentsize)
  bounds : ∀ i : Fin (hdr p es .shnum), secs v p es i .kind=8 ∨
    secs v p es i .offset+secs v p es i .fileSize≤p.staged.size+p.advance
  names : Names (projected v p es).sections (hdr p es .shstrndx)
theorem original_prefix_byte {src : ByteArray} (lt : j < n) : (src.extract 0 n)[j]? = src[j]? := by
  by_cases inside : j < src.size
  · have exists' : j < (src.extract 0 n).size := by simp [ByteArray.size_extract]; omega
    rw [getElem?_pos (src.extract 0 n) j exists',getElem?_pos src j inside]
    simp [ByteArray.getElem_extract]
  · have outside : ¬ j < (src.extract 0 n).size := by simp [ByteArray.size_extract]; omega
    rw [getElem?_neg (src.extract 0 n) j outside,getElem?_neg src j inside]

theorem identify_prefix {src : ByteArray} (long : 7 ≤ n) : identify (src.extract 0 n) = identify src := by
  have small : min 4 n = 4 := Nat.min_eq_left (by omega)
  simp only [identify,ByteArray.extract_extract,Nat.zero_add,small,original_prefix_byte (show 4 < n by omega),
    original_prefix_byte (show 5 < n by omega),original_prefix_byte (show 6 < n by omega)]


theorem fresh (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (g : Geometry v p m es) (em : p.emit=.ok out) :
    view out=.ok (projected v p es) := by
  obtain ⟨z,hz,sz,_,_,frame⟩ := image p m es hp
  rw [em] at hz; cases hz
  have record (s : Schema) (old new_ : Nat) (r : RecordAt p m es s old new_) :
      p.format.field out s new_=cols p es s old := by
    funext k
    obtain ⟨use,addr⟩ := r k
    unfold Format.field
    rw [addr]
    exact column p m es hp em _ use
  apply view_columns
  · have head := frame _ g.ident
    have low : out.extract 0 16=p.staged.extract 0 16 := by simpa [Surfaced,physical,g.identPos,Span.bytes] using head
    rw [←identify_prefix (src:=out) (n:=16) (by decide),low,identify_prefix (by decide),g.oldFormat]
  · exact record _ _ _ g.header
  · rw [sz]; exact g.fits
  · intro i hi; exact record _ _ _ (g.ph ⟨i,hi⟩)
  · intro i hi; exact record _ _ _ (g.sh ⟨i,hi⟩)
  · intro i hi; rw [sz]; exact g.bounds ⟨i,hi⟩
  · exact g.names

/-- Section-name selection consults the original name pool at its transported file
    location and the new declarations derived from the original row ordinals. -/
theorem named (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) (hp : Profile p m es)
    (g : Geometry v p m es) (em : p.emit=.ok out) (oldNames : Span) (names selected : ClassView.Section) (name : String)
    (ns : (projected v p es).sections[(projected v p es).names]?=some names)
    (owner : names.kind=3) (pos : names.file=Surfaced p oldNames) (h : Frame p m es oldNames)
    (found : (projected v p es).sections.find? (fun s =>
      (StringTable.mk (oldNames.bytes p.staged)).lookup s.name==some name.toUTF8)=some selected) :
    (do (← view out).section out name)=.ok selected := by
  obtain ⟨z,hz,_,_,_,frame⟩ := image p m es hp
  rw [em] at hz; cases hz
  change (projected v p es).sections.find? (fun s => (StringTable.mk (oldNames.bytes p.staged)).lookup s.name==some name.toByteArray)=some selected at found
  simp [fresh v p m es hp g em,View.section,ns,owner,pos,frame _ h,found,bind,Except.bind,pure,Except.pure]

end Fields.Columns
#print axioms Fields.Columns.named
