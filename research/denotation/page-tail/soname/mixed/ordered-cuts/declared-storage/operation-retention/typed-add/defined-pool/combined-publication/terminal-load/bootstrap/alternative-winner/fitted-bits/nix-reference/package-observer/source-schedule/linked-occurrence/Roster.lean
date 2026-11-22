import Patchelf.Elf.MappedPathSet
open Patchelf Elf ClassView
def main (args : List String) : IO Unit := do
  let [file,address] := args | throw (IO.userError "ELF address")
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no enrolled path roles")
  let some (t,p,ns) := s.symbolRefs[0]? | throw (IO.userError "no original DYNSYM")
  let some (some (index,text)) := ns[1]? | throw (IO.userError "no named row 1")
  let sites ← IO.ofExcept (MappedPathSet.pools src s)
  let uses := MappedPathSet.nameReads s sites (fun _ => #[])
  let hit (span : Span) := span.pos ≤ address.toNat! && address.toNat! < span.pos+span.len
  let full ← IO.ofExcept (MappedPathSet.prepare src s 29 true false)
  let howMany := fun (rs : List Span) => (rs.countP hit,rs.length)
  let narrow ← IO.ofExcept (MappedPathSet.prepare src s 29 false false)
  let coords := sites.flatMap fun (r,sp) => r.symbolRefs.toList.filterMap fun xs =>
    (xs[1]?.join).map fun (i,b) => (sp.pos+i,b.size+1)
  IO.println s!"table={t} row=1 st_name={index} span={p.pos+index}+{text.size+1} pools={sites.length} whole={howMany full.reads} narrow={howMany narrow.reads} symbols={howMany uses} mapped={coords.length} mappedDistinct={repr coords.eraseDups}"
