import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected one ELF file")
  let src ← IO.FS.readBinFile source
  let v ← IO.ofExcept (view src)
  let row := fun i => v.format.field src v.format.program (v.phBase i)
  for i in [:v.segments.size] do
    if row i .kind == 1 then
      IO.println s!"LOAD VA={row i .address} file={row i .fileSize} memory={row i .memorySize}"
  let showSpan := fun (s : Span) => (s.pos,s.len)
  for (sh,i) in v.sections.zipIdx do
    if sh.kind == 6 then
      let rows ← IO.ofExcept (v.format.rows src ⟨sh.file.pos,sh.file.len/v.format.dynamic.size*v.format.dynamic.size⟩)
      IO.println s!"SHT_DYNAMIC {i} VA={sh.addr} extent={sh.file.len} active={rows.size}"
  let ds ← IO.ofExcept (InitialLoadTail.fromImage src)
  for (mode,reads) in ds do
    let (ls,base) ← IO.ofExcept (InitialLoadTail.activation v src mode)
    let (_,rows) ← IO.ofExcept (v.mappedDynamic src ls base)
    IO.println s!"{match mode with | .linuxMain => "linuxMain" | .glibcOpened => "glibcOpened" | .both => "both"} PT_DYNAMIC={repr ((v.dynamicExtents src base).map showSpan)} active={rows.size} elected={repr (reads.map (fun r => showSpan r.1))}"
