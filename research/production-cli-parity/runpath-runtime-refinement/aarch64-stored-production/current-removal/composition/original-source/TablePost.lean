import Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView
structure TableSpans where
  elf : Span
  program : Span
  sections : Span

def Format.tableSpans (f : Format) (hdr : ByteArray) : TableSpans :=
  let read := f.field hdr f.header 0
  ⟨⟨0,f.header.size⟩,⟨read .phoff,read .phnum*read .phentsize⟩,
    ⟨read .shoff,read .shnum*read .shentsize⟩⟩

def tablesAt (fmt : Format) (hdr : ByteArray) (fileSize : Nat)
    (program sectionRow : Format → Nat → Slot → Nat)
    (project : { v : View // (v.ehdr,v.pht,v.sht) =
      ((fmt.tableSpans hdr).elf,(fmt.tableSpans hdr).program,(fmt.tableSpans hdr).sections) } → α) :
    Except String α := do
  let f := fmt
  let header := f.header.size
  unless header ≤ hdr.size do throw "truncated ELF header"
  let read := f.field hdr f.header 0
  let obj := read .kind
  unless obj == 2 || obj == 3 do throw "wrong ELF type"
  let po := read .phoff
  let so := read .shoff
  let ps := read .phentsize
  let pn := read .phnum
  let ss := read .shentsize
  let sn := read .shnum
  let names := read .shstrndx
  unless po + pn*ps ≤ fileSize do throw "program header table out of bounds"
  unless so + sn*ss ≤ fileSize do throw "section header table out of bounds"
  unless ps == f.program.size do throw "program headers have wrong size"
  unless ss == f.sectionTable.size do throw "section headers have wrong size"
  unless names < sn do throw "string table index out of bounds"
  unless read .version == 1 && read .ehsize == header do throw "invalid ELF header version or size"
  let mut segments := #[]
  for i in [:pn] do
    let base := po + i*ps
    let p := program f base
    let flags := f.program.locate .flags base
    segments := segments.push ⟨p .kind, ⟨p .offset,p .fileSize⟩,
      p .flags, flags.pos + f.digit flags.len 0⟩
  let mut sections := #[]
  for i in [:sn] do
    let s := sectionRow f (so+i*ss)
    let file := Span.mk (s .offset) (s .fileSize)
    let kind := s .kind
    unless kind == 8 || file.within fileSize do
      throw (if file.pos > fileSize then "data offset extends past file end" else "data region extends past file end")
    sections := sections.push ⟨s .name,kind,file,s .address,s .link⟩
  checkNameOffsets sections names (·.file.len) (·.name)
  return project ⟨⟨f,obj,names,⟨0,header⟩,⟨po,pn*ps⟩,⟨so,sn*ss⟩,sections,segments⟩,rfl⟩
private theorem project_ite (f : α → β) (p : Prop) [Decidable p] (a b : Except ε α) :
    f <$> (if p then a else b) = if p then f <$> a else f <$> b := by split <;> rfl

theorem table_projection (f : Format) (hdr : ByteArray) (size : Nat) (p s : Format → Nat → Slot → Nat)
    (projection : { v : View // (v.ehdr,v.pht,v.sht) =
       ((f.tableSpans hdr).elf,(f.tableSpans hdr).program,(f.tableSpans hdr).sections)} → α) :
    projection <$> tablesAt f hdr size p s id = tablesAt f hdr size p s projection := by
  unfold tablesAt
  simp only [project_ite,map_bind,map_pure,id_eq]
/-- The annotated parser projected to original data is the historical parser by reduction. -/
theorem shared_original (hdr) (size) (p s) :
    viewTables hdr size p s = (do let f ← identify hdr; tablesAt f hdr size p s Subtype.val) := rfl

theorem view_geometry (known : identify hdr = .ok f) (success : viewTables hdr size p s = .ok v) :
    (v.ehdr,v.pht,v.sht) = ((f.tableSpans hdr).elf,(f.tableSpans hdr).program,(f.tableSpans hdr).sections) := by
  rw [shared_original,known] at success
  change tablesAt f hdr size p s Subtype.val = .ok v at success
  rw [← table_projection] at success
  cases typed : tablesAt f hdr size p s id with
  | error reason => simp [typed,Functor.map,Except.map] at success
  | ok selected =>
    simp [typed,Functor.map,Except.map] at success
    exact success ▸ selected.property
end Patchelf.Elf.ClassView
