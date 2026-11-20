import LiveNameInfix
import Patchelf.Elf.ClassPlacement

open Patchelf.Elf Patchelf.Elf.ClassView

private def occurrences (bytes needle : ByteArray) : List Nat := Id.run do
  let mut out := []
  for i in [:bytes.size] do
    if bytes.extract i (i+needle.size) == needle then out := i :: out
  return out.reverse

def main (args : List String) : IO Unit := do
  let hash := "wqgd8pbgnxrvjqhrywaqfvm0n4l08kp7".toUTF8
  unless hash.size == 32 && hash.data.all (fun c => c.toNat < 128) do
    throw (IO.userError "invalid registered fixture hash")
  for path in args do
    let src ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view src)
    let mut hits := 0
    for (table,si) in v.sections.zipIdx do
      if table.kind == 11 then
        let some pool := v.sections[table.link]? | throw (IO.userError "missing linked pool")
        unless pool.kind == 3 && pool.file.pos+pool.file.len ≤ src.size do
          throw (IO.userError "linked pool not file-backed STRTAB")
        for i in [:table.file.len/v.format.symbol.size] do
          let index := v.format.field src v.format.symbol
            (table.file.pos+i*v.format.symbol.size) .name
          if index != 0 then
            match hit : (StringTable.mk (pool.file.bytes src)).lookup index with
            | none => throw (IO.userError "invalid actual linked symbol name")
            | some name =>
              IO.println s!"lookup table={si} symbol={i} index={index} text={String.fromUTF8! name}"
              for k in [:name.size] do
               if hashAt : name.extract k (k+hash.size) = hash then
                have registered : hash.data.toList <:+: name.data.toList :=
                  hashAt ▸ LiveNameInfix.extract_infix name k (k+hash.size)
                have _forced := LiveNameInfix.file_contains src pool.file index name hash hit registered
                hits := hits+1
                IO.println s!"name table={si} symbol={i} index={index} text={String.fromUTF8! name}"
    IO.println s!"file={(System.FilePath.mk path).fileName.getD path} live_hash_names={hits} raw_hash_offsets={occurrences src hash}"
