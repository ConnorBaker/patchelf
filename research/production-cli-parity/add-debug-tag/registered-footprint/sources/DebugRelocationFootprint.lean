import Patchelf.Elf.ClassPlacement

namespace Patchelf.Elf.ClassView.DebugTag

structure RelocationFootprint where
  files : List Span := []
  tables : List Span := []
  stores : List Span := []
  deriving Repr

/-- Initial file bytes and virtual intervals used by the registered Linux i386
    relocations. Tables and COPY-size fields must each have one file origin.
    A COPY's requesting symbol bounds its write for every provider size. -/
def relocationFootprint (v : View) (src : ByteArray) (layers : List LoadPages)
    (rows : Array (Nat × Nat)) : Except String RelocationFootprint := do
  need (v.linuxI386 src) "relocation footprint requires Linux i386"
  let roles ← v.observeRelocationRows src (some layers) rows fun _ va t origins => (va,t,origins)
  let f := v.format
  let mut out : RelocationFootprint := {}
  for (va,t,origins) in roles do
    if t.records.isEmpty then continue
    let table : Span := ⟨va,t.records.size⟩
    need (table.within (2^32)) "wrapping runtime relocation table"
    let file ← v.runtimeOrigin (some layers) src table.pos table.len
    out := {out with files := file :: out.files, tables := table :: out.tables}
    for word in origins do
      for pos in word do
        if let some i := pos then out := {out with files := ⟨i,1⟩ :: out.files}
    for addr in relativeOffsets f t.kind t.records do
      out := {out with stores := ⟨addr,4⟩ :: out.stores}
    if t.kind == 36 then continue
    let stride := if t.kind == 7 then 12 else 8
    for i in [:t.records.size/stride] do
      let addr := f.read t.records (i*stride) 4
      let info := f.read t.records (i*stride+4) 4
      let typ := info%256
      need (i ≥ t.relativeCount.getD 0 || typ == 8) "unsupported counted relocation prefix"
      if typ == 0 || (typ == 8 && t.kind == 17) then continue
      let mut size := 4
      if typ == 5 then
        let base ← dynamicValue rows 6 "COPY symbol table" "missing COPY symbol table"
        let ent ← dynamicValue rows 11 "COPY symbol stride" "missing COPY symbol stride"
        need (ent == f.symbol.size) "invalid COPY symbol stride"
        let field := f.symbol.locate .fileSize (base+info/256*ent)
        need (field.within (2^32)) "wrapping COPY size field"
        let pos ← v.runtimeOrigin (some layers) src field.pos field.len
        size := f.read src pos.pos pos.len
        out := {out with files := pos :: out.files, tables := field :: out.tables}
      else
        need ([6,7,8].contains typ) "unsupported i386 relocation write"
      need (addr+size ≤ 2^32) "overflowing i386 relocation write"
      out := {out with stores := ⟨addr,size⟩ :: out.stores}
      if typ == 7 then
        for j in [:4] do
          if let some pos ← initialOffset layers src.size (addr+j) then
            out := {out with files := ⟨pos,1⟩ :: out.files}
  return out

end Patchelf.Elf.ClassView.DebugTag
