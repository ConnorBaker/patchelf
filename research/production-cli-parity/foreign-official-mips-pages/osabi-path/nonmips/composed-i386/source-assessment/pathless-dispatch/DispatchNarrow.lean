import QueryTrace
import Prefix
import Patchelf.Elf.StoredRunpathReader
open Patchelf.Elf
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded

private theorem bind_ok {q : Except String α} {k : α → Except String β}
    (h : (q >>= k) = .ok o) : ∃ x, q=.ok x ∧ k x=.ok o := by
  cases q with
  | error e => contradiction
  | ok x => exact ⟨x,rfl,h⟩

private theorem pass {cond : Prop} [Decidable cond] {k : PUnit → Except String α} {e : String}
    (ok : (if cond then pure () >>= k else throw e >>= k)=.ok o) : k ()=.ok o := by
  split at ok <;> first | exact ok | contradiction

theorem formatOfView (h : viewTables hdr size program sectionRow=.ok v) : identify hdr=.ok v.format := by
  unfold viewTables at h
  obtain ⟨f,id,h⟩ := bind_ok h
  iterate 8 (replace h := pass h)
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  exact id

private theorem tablesFormat (tab : (tables size).run src=.ok ((v,p,s),ss)) : identify src=.ok v.format := by
  simp only [tables,bind_read,fetch,lift_read,guardQ,Pure.pure,give,Except.ok.injEq,Prod.mk.injEq] at tab
  obtain ⟨_,_,_,⟨rfl,_⟩,tail,_⟩ := tab
  obtain ⟨f,_,_,⟨id,_⟩,tail,_⟩ := tail
  obtain ⟨_,_,_,⟨rfl,_⟩,tail,_⟩ := tail
  iterate 3 (obtain ⟨_,_,_,_,tail,_⟩ := tail)
  obtain ⟨v',_,_,⟨viewed,_⟩,eq,_⟩ := tail
  have id' := formatOfView viewed
  have seven : 7 ≤ f.header.size := by cases f with | mk w e => cases w <;> cases e <;> decide
  rw [←eq.1.1]
  simpa only [Span.bytes,Nat.zero_add,Fields.Columns.identify_prefix seven] using id'

theorem read_narrow (hv : view src=.ok v) (narrow : v.format.wide=false) :
    ∃ e, read src=.error e := by
  cases seen : read src with
  | error e => exact ⟨e,rfl⟩
  | ok result =>
    unfold read at seen
    obtain ⟨⟨h,ss⟩,got,_⟩ := bind_ok seen
    unfold header at got
    obtain ⟨⟨v',p,s⟩,_,_,tabs,tail,_⟩ := bind_read.mp got
    have same := (formatOfView hv).symm.trans (tablesFormat tabs)
    have width := congrArg Format.wide (Except.ok.inj same)
    obtain ⟨_,_,_,_,tail,_⟩ := bind_read.mp tail
    obtain ⟨_,_,_,guard,_,_⟩ := bind_read.mp tail
    simp [guardQ,lift_read,need,←width,narrow] at guard
end Patchelf.Elf.ClassView.StoredRunpath
