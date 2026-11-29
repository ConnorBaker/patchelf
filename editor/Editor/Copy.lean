import Editor.Header

namespace Editor.Header

/-- Original directory observations required to publish an unchanged file after header admission. -/
def copyAdmission (src : ByteArray) : Except String Unit := do
  let f := format src
  let p ← tableSpec src true
  unless p.pos + p.count * p.stride ≤ src.size do throw "program header table out of bounds"
  let s ← tableSpec src false
  unless s.count != 0 do
    throw "no section headers. The input file is probably a statically linked, self-decompressing binary"
  unless s.pos + s.count * s.stride ≤ src.size do throw "section header table out of bounds"
  unless p.stride == f.stride true do throw "program headers have wrong size"
  unless s.stride == f.stride false do throw "section headers have wrong size"
  let k ← f.read src (f.pick 50 62) 2
  unless k < s.count do throw "string table index out of bounds"
  let base := s.pos + k * s.stride
  let off ← f.read src (base + f.rowOffset false) f.width
  let len ← f.read src (base + f.rowSize false) f.width
  unless off ≤ src.size do throw "string table offset out of bounds"
  unless off + len ≤ src.size do throw "data region extends past file end"
  unless len != 0 do throw "string table size is zero"
  unless src[off + len - 1]? == some 0 do throw "string table is not zero terminated"
  unless ∀ i, i < s.count - 1 →
      ((f.read src (s.pos + (i+1)*s.stride) 4).toOption.getD len) < len do
    throw "section name offset out of bounds"

end Editor.Header
