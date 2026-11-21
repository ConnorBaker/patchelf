import DirectorySource
import FixedModel
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion Fields.Columns
namespace CacheRemoval
private theorem row_bound (offset n stride i : Nat) (hi : i<n) :
    offset+i*stride+stride ≤ offset+n*stride := by
  have h := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hi)
  simpa only [Nat.succ_mul,Nat.add_assoc] using Nat.add_le_add_left h offset

/-- The already-enrolled source model derives the actual whole-table query.
    No query on future bytes is required to acquire the Frame. -/
theorem directory (p : Model) (g : p.Frame) :
    ∃ ph sh ss, (tables p.size).run p.out=.ok ((p.v,ph,sh),ss) ∧
      (∀ i<p.h .phnum,ph i=p.ph i) ∧ (∀ i<p.h .shnum,sh i=p.sh i) := by
  have length : p.out.size=p.size := placed_size _ _ g.install
  have headfit : p.format.header.size≤p.out.size := length ▸ g.fits.sizeFit
  have header := rowAt_eq (f:=p.format) p.src p.ws g.install g.header
  change p.format.field p.out p.format.header 0=p.h at header
  have whole : identify p.out=.ok p.format := by
    rw [←identify_prefix (src:=p.out) (n:=8) (by decide),p.identBytes g]
    exact g.encoding
  have ident (n : Nat) (hn : 7≤n) : identify ((Span.mk 0 n).bytes p.out)=.ok p.format := by
    simpa only [Span.bytes,Nat.zero_add] using (identify_prefix (src:=p.out) hn).trans whole
  have seven : 7≤p.format.header.size := by cases hf:p.format with | mk w e => cases w <;> cases e <;> decide
  have headerSlice : p.format.field ((Span.mk 0 p.format.header.size).bytes p.out) p.format.header 0 = p.h := by
    funext slot
    exact (p.format.field_bytes p.out p.format.header 0 (by simpa using headfit) slot).trans (congrFun header slot)
  obtain ⟨ph,sh,parsed,hp,hs⟩ := tables_columns p.out p.size p.format p.h p.ph p.sh
    (ident 16 (by decide)) (ident _ seven)
    headerSlice
    g.fits (by simp [Span.bytes,ByteArray.size_extract,Nat.min_eq_left headfit])
    (by
      intro i hi; funext slot
      let base := p.h .phoff+i*p.h .phentsize
      have lo : p.h .phoff≤base := by simp [base]
      have rb := row_bound (p.h .phoff) (p.h .phnum) (p.h .phentsize) i hi
      have limits := p.format.program.locate_bounds base slot
      have bound : (p.format.program.locate slot base).pos+(p.format.program.locate slot base).len≤p.h .phoff+p.h .phnum*p.h .phentsize := by
        have cap : base+p.format.program.size ≤ p.h .phoff+p.h .phnum*p.h .phentsize := by
          simpa only [base,←g.fits.ph] using rb
        exact Nat.le_trans limits.2 cap
      have eq := table_field ⟨p.h .phoff,p.h .phnum*p.h .phentsize⟩ p.out p.format p.format.program base slot
        (length ▸ g.fits.pht) lo bound
      have raw := congrFun (rowAt_eq (f:=p.format) p.src p.ws g.install (g.programs ⟨i,hi⟩)) slot
      simpa only [base,Nat.add_sub_cancel_left] using eq.trans raw)
    (by
      intro i hi; funext slot
      let base := p.h .shoff+i*p.h .shentsize
      have lo : p.h .shoff≤base := by simp [base]
      have rb := row_bound (p.h .shoff) (p.h .shnum) (p.h .shentsize) i hi
      have limits := p.format.sectionTable.locate_bounds base slot
      have bound : (p.format.sectionTable.locate slot base).pos+(p.format.sectionTable.locate slot base).len≤p.h .shoff+p.h .shnum*p.h .shentsize := by
        have cap : base+p.format.sectionTable.size ≤ p.h .shoff+p.h .shnum*p.h .shentsize := by
          simpa only [base,←g.fits.sh] using rb
        exact Nat.le_trans limits.2 cap
      have eq := table_field ⟨p.h .shoff,p.h .shnum*p.h .shentsize⟩ p.out p.format p.format.sectionTable base slot
        (length ▸ g.fits.sht) lo bound
      have raw := congrFun (rowAt_eq (f:=p.format) p.src p.ws g.install (g.sections ⟨i,hi⟩)) slot
      simpa only [base,Nat.add_sub_cancel_left] using eq.trans raw)
    (fun i hi => g.bounds ⟨i,hi⟩) g.names
  exact ⟨ph,sh,_,parsed,hp,hs⟩
end CacheRemoval
#print axioms CacheRemoval.directory
