import Editor.Copy
open Editor.Header

theorem sectionlessCopy (src : ByteArray) (p s : TableSpec) (program : tableSpec src true = .ok p)
    (bounded : p.pos + p.count*p.stride ≤ src.size) (sections : tableSpec src false = .ok s)
    (none : s.count = 0) : copyAdmission src =
      .error "no section headers. The input file is probably a statically linked, self-decompressing binary" := by
  simp [copyAdmission,program,bounded,sections,none,bind,Except.bind]
  rfl
