import TablePost
import NoteMemoryView
import Patchelf.Elf.ClassViewFrame
namespace Patchelf.Elf.ClassView

private theorem field_window (f : Format) (src : ByteArray) (schema : Schema) (pos count i : Nat)
    (fit : pos+count*schema.size ≤ src.size) (lt : i < count) (k : Slot) :
    f.field ((Span.mk pos (count*schema.size)).bytes src) schema (i*schema.size) k =
      f.field src schema (pos+i*schema.size) k := by
  have b := (schema.locate_bounds 0 k).2
  have n := Nat.mul_le_mul_right schema.size (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at n
  simp only [Format.field,schema.locate_offset k (i*schema.size),schema.locate_offset k (pos+i*schema.size)]
  simpa only [Nat.add_assoc] using (Span.mk pos (count*schema.size)).read_bytes src fit f
    (i*schema.size+(schema.locate k 0).pos) (schema.locate k 0).len (by dsimp; omega)

theorem traced_callbacks {f : Format} {hdr src : ByteArray} (id : identify hdr = .ok f)
    (ps : f.field hdr f.header 0 .phentsize = f.program.size)
    (ss : f.field hdr f.header 0 .shentsize = f.sectionTable.size)
    (hp : (f.tableSpans hdr).program.pos + (f.tableSpans hdr).program.len ≤ src.size)
    (hs : (f.tableSpans hdr).sections.pos + (f.tableSpans hdr).sections.len ≤ src.size) :
    viewTables hdr src.size
      (fun g base => g.field ((f.tableSpans hdr).program.bytes src) g.program (base-(f.tableSpans hdr).program.pos))
      (fun g base => g.field ((f.tableSpans hdr).sections.bytes src) g.sectionTable (base-(f.tableSpans hdr).sections.pos)) =
    viewTables hdr src.size (fun g => g.field src g.program) (fun g => g.field src g.sectionTable) := by
  apply DormantFrame.tables_callbacks
  · intro g ident i hi slot _
    cases Except.ok.inj (ident.symm.trans id)
    simp only [Format.tableSpans,ps,Nat.add_sub_cancel_left] at hp ⊢
    exact field_window _ _ _ _ _ _ hp hi slot
  · intro g ident i hi
    cases Except.ok.inj (ident.symm.trans id)
    funext slot
    simp only [Format.tableSpans,ss,Nat.add_sub_cancel_left] at hs ⊢
    exact field_window _ _ _ _ _ _ hs hi slot
end Patchelf.Elf.ClassView
#print axioms Patchelf.Elf.ClassView.traced_callbacks
