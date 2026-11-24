import Editor.Header

private def prior (b : ByteArray) : Except String Unit :=
  let byte := fun i : Nat => b.data[i]?
  let (lo,hi) := if byte 5 == some 2 then (17,16) else (16,17)
  if b.size < 52 then .error "missing ELF header"
  else if !(byte 0 == some 127 && byte 1 == some 69 && byte 2 == some 76 && byte 3 == some 70) then .error "not an ELF executable"
  else if byte 6 != some 1 then .error "unsupported ELF version"
  else if !(byte 4 == some 1 || byte 4 == some 2) then .error "ELF executable is not 32 or 64 bit"
  else if !(byte 5 == some 1 || byte 5 == some 2) then .error "unsupported ELF byte order"
  else if byte 4 == some 2 && b.size < 64 then .error "missing ELF header"
  else if byte hi == some 0 && (byte lo == some 2 || byte lo == some 3) then .ok ()
  else .error "wrong ELF type"

theorem check_eq_prior (b : ByteArray) : Editor.Header.check b = prior b := by
  by_cases size : b.size < 52 <;>
    cases magic : !(b.data[0]? == some 127 && b.data[1]? == some 69 && b.data[2]? == some 76 && b.data[3]? == some 70) <;>
    cases version : (b.data[6]? != some 1) <;>
    cases cls : !(b.data[4]? == some 1 || b.data[4]? == some 2) <;>
    cases order : (b.data[5]? == some 2) <;>
    simp only [Editor.Header.check, Editor.Header.checkPrefix, prior, size, magic, version, cls, order,
      Bool.false_eq_true, ↓reduceIte] <;> rfl
