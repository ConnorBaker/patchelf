import LayoutRights
import Patchelf.Elf.SourceInsertion.MappedPath
open Patchelf Elf ClassView I386Image Fields.Columns
namespace PrefixFamily

structure Backed (p : Model) (pages : List LoadPages) (a n pos : Nat) : Prop where
  elected : pageOrigin pages ⟨a,n⟩=some pos
  fits : pos+n≤p.size

theorem backed_origin (p : Model) (f : p.Frame) (g : Geometry p) (s : Backed p g.pages a n pos) :
    ∃ x, p.origin f g a n=.ok x ∧ x.val=pos := by
  unfold Model.origin
  split
  · rename_i bad; rw [s.elected] at bad; contradiction
  · rename_i found he; have eq := Option.some.inj (he.symm.trans s.elected); subst found
    simp only [granted s.fits,bind,Except.bind]; exact ⟨_,rfl,rfl⟩

/-- Numeric columns for the source-generated row schedule and its first terminator. -/
structure ActiveAt (p : Model) (ext : Span) (rows : Array (Nat × Nat)) (o : Nat) : Prop where
  whole : ext.len%p.format.dynamic.size=0
  room : rows.size<ext.len/p.format.dynamic.size
  fields : ∀ i : Fin rows.size, let base := o+i.val*p.format.dynamic.size
    p.support p.format.dynamic base ∧ rows[i].1≠0 ∧ p.row p.format.dynamic base .tag=rows[i].1 ∧
      p.row p.format.dynamic base .value=rows[i].2
  term : let base := o+rows.size*p.format.dynamic.size
    p.support p.format.dynamic base ∧ p.row p.format.dynamic base .tag=0

theorem active_at (p : Model) (f : p.Frame) (g : Geometry p)
    (b : Backed p g.pages g.ext.pos g.ext.len pos) (a : ActiveAt p g.ext rows pos) :
    ∃ x, p.active f g rows=.ok x := by
  obtain ⟨⟨o,bk⟩,h,rfl⟩ := backed_origin p f g b
  unfold Model.active
  simp only [granted a.whole,granted a.room,h,bind,Except.bind]
  obtain ⟨_,_⟩ := bk
  simp (disch := first | exact a.fields | exact a.term) only [granted]
  exact ⟨_,rfl⟩

theorem mapped_at (p : Model) (f : p.Frame) (g : Geometry p) (rows : Array (Nat × Nat))
    (seen : p.v.activeRuntimeRows p.out g.ext.pos g.ext.len (some g.pages)=.ok rows)
    (tab : dynamicValue rows 5 "runtime string-table coordinate" "missing tag"=.ok a)
    (len : dynamicValue rows 10 "runtime string-table coordinate" "missing tag"=.ok p.move.payload.size)
    (b : Backed p g.pages a p.move.payload.size p.move.file.pos) :
    ∃ x, p.mappedPath f g rows seen=.ok x := by
  obtain ⟨⟨o,hb⟩,h,e⟩ := backed_origin p f g b
  unfold Model.mappedPath
  simp only [read_ok tab,read_ok len,bind,Except.bind,h]
  change o=p.move.file.pos at e
  subst o
  obtain ⟨_,_⟩ := hb
  simp only [granted (And.intro (Eq.refl _) (Eq.refl _))]
  exact ⟨_,rfl⟩

end PrefixFamily
#print axioms PrefixFamily.active_at
#print axioms PrefixFamily.mapped_at
