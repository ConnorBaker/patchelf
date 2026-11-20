import MipsPrelude
namespace Patchelf.Elf.ClassView.MipsPrelude
open StoredNeeded

def dynReads (f : Format) (s : Span) := (List.range (s.len/f.dynamic.size)).flatMap fun i =>
  [f.dynamic.locate .tag (s.pos+i*f.dynamic.size),f.dynamic.locate .value (s.pos+i*f.dynamic.size)]

theorem rows_frame (f : Format) (s : Span) (license : Licensed src ws (dynReads f s)) (term : Bool) :
    f.rows (emit src ws) s term = f.rows src s term := by
  have same (i : Nat) (hi : i < s.len/f.dynamic.size) (slot : Slot)
      (which : slot = .tag ∨ slot = .value) :
      f.field (emit src ws) f.dynamic (s.pos+i*f.dynamic.size) slot = f.field src f.dynamic (s.pos+i*f.dynamic.size) slot := by
    apply DormantFrame.read_licensed src ws _ license
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_range.mpr hi,by rcases which with rfl | rfl <;> simp⟩
  unfold Format.rows
  simp only [emit_size]
  split <;> try rfl
  simp only [pure_bind]
  congr 1
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  apply List.forIn'_congr rfl rfl
  intro i member acc
  have hi : i < s.len/f.dynamic.size := by simpa using member
  simp only [same i hi .tag (Or.inl rfl),same i hi .value (Or.inr rfl)]

def linkedReads (v : View) (names dyn pool : Section) := [names.file,pool.file] ++ dynReads v.format dyn.file

theorem linked_frame (v : View) (names dyn pool : Section)
    (shstr : v.sections[v.names]? = some names)
    (dynamic : v.section src ".dynamic" = .ok dyn) (strtab : v.section src ".dynstr" = .ok pool)
    (license : Licensed src ws (linkedReads v names dyn pool)) :
    v.dynamicStrings (emit src ws) = v.dynamicStrings src := by
  have sec (key : String) : v.section (emit src ws) key = v.section src key := by
    simp only [View.section,shstr,emit_read license (s:=names.file) (by simp [linkedReads])]
  have rows := rows_frame v.format dyn.file (ws:=ws) (src:=src)
    ⟨license.1,fun s hs => license.2 s (by simp [linkedReads,hs])⟩ true
  simp only [View.dynamicStrings,sec,dynamic,strtab,Bind.bind,Except.bind,rows,
    emit_read license (s:=pool.file) (by simp [linkedReads])]
end Patchelf.Elf.ClassView.MipsPrelude
