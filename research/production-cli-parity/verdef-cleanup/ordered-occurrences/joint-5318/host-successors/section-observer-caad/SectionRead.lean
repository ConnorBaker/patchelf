import Patchelf.Elf.ClassView

namespace Patchelf.Elf.ClassView

theorem aligned_dynamicStrings (v : View) (bs : ByteArray) (dyn : Section)
    (row : v.section bs ".dynamic" = .ok dyn)
    (align : dyn.file.pos % v.format.word = 0) :
    v.dynamicStrings bs true = v.dynamicStrings bs false := by
  simp [View.dynamicStrings, row, align, bind, Except.bind]

theorem nobits_dynamicStrings (v : View) (bs : ByteArray) (dyn : Section)
    (row : v.section bs ".dynamic" = .ok dyn) (kind : dyn.kind = 8) (strict : Bool) :
    v.dynamicStrings bs strict = .ok #[] := by
  simp [View.dynamicStrings, row, kind, bind, Except.bind, pure, Except.pure]

theorem unaligned_dynamicStrings (v : View) (bs : ByteArray) (dyn : Section)
    (row : v.section bs ".dynamic" = .ok dyn) (kind : dyn.kind ≠ 8)
    (align : dyn.file.pos % v.format.word ≠ 0) :
    v.dynamicStrings bs true = .error "section content is not naturally aligned" := by
  simp [View.dynamicStrings, row, kind, align, bind, Except.bind, pure, Except.pure]

end Patchelf.Elf.ClassView
