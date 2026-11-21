import ImportSame
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend DirectRelocations I386Relocations
open ImportPlacement
namespace PrefixFamily
abbrev roleAt (p : Model) (pages : List LoadPages) (origin : Nat) (ext : Span) (rows : Tags) : PathNameRole :=
  ⟨ext,origin,pages,rows,p.move.payload,#[],#[],#[]⟩

theorem predicted_at (p : Model) (rows : Tags) (s : Sample p (rows:=rows))
    (tab : dynamicValue rows 5 "runtime string-table coordinate" "missing tag"=.ok addr)
    (len : dynamicValue rows 10 "runtime string-table coordinate" "missing tag"=.ok p.move.payload.size)
    (back : Backed p s.geometry.pages addr p.move.payload.size p.move.file.pos) :
    ∃ c, predicted p rows s=.ok c ∧ c.v=p.v ∧ c.size=p.size ∧
      c.role=roleAt p s.geometry.pages s.geometry.origin s.geometry.ext rows ∧
      ∀ a n, (Subtype.val <$> c.read a n)=(Subtype.val <$> p.mappedBytes s.frame s.geometry a n) := by
  obtain ⟨⟨o,hb⟩,h,e⟩ := backed_origin p s.frame s.geometry back
  change o=p.move.file.pos at e
  subst o
  obtain ⟨_,_⟩ := hb
  unfold predicted
  simp only [read_ok tab,read_ok len,bind,Except.bind,h,granted (And.intro (Eq.refl _) (Eq.refl _))]
  exact ⟨_,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem val_ok {α : Type} {f : α → Prop} {e : Except String (Subtype f)} {d : α}
    (h : (Subtype.val <$> e)=.ok d) : ∃ x, e=.ok x ∧ x.val=d := by
  cases he : e with
  | error msg => simp [he,Functor.map,Except.map] at h
  | ok x => exact ⟨x,rfl,by simpa [he,Functor.map,Except.map] using h⟩

def SourceWindow (a : Captured src) (p : Model) (pages : List LoadPages) (va n : Nat) : Prop :=
  ∃ raw, bytesRead a va n=.ok raw ∧ raw.size=n ∧ Nonempty (RecordAt p pages va raw)

theorem mapped_value (p : Model) (f : p.Frame) (g : Geometry p) (r : RecordAt p g.pages addr raw) :
    (Subtype.val <$> p.mappedBytes f g addr raw.size)=.ok raw := by
  obtain ⟨x,h,hx⟩ := mapped_record p f g r
  simp [h,hx,Functor.map,Except.map]

theorem matched_source {a : Captured src} {b : Captured dst} {p : Model} {f : p.Frame} {g : Geometry p}
    (read : ∀ va n, bytesRead b va n=(Subtype.val <$> p.mappedBytes f g va n))
    (h : SourceWindow a p g.pages va n) : Matched a b va n := by
  obtain ⟨raw,old,rfl,⟨r⟩⟩ := h
  exact ⟨raw,old,(read ..).trans (mapped_value p f g r)⟩
end PrefixFamily
#print axioms PrefixFamily.predicted_at
#print axioms PrefixFamily.matched_source
