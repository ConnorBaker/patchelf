import TypedPublication
import TypedDynamic
open Patchelf.Elf Patchelf.Research.ProductionRemoval

deriving instance DecidableEq for DynEntry
deriving instance DecidableEq for Symbol
deriving instance DecidableEq for StringTable
deriving instance DecidableEq for SectionContent
deriving instance DecidableEq for ElfIdent
deriving instance DecidableEq for ElfHeader

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw <| IO.userError message

def main (args : List String) : IO Unit := do
  let [oldFile,newFile] := args | throw <| IO.userError "supply source and actual output"
  let src ← IO.FS.readBinFile oldFile
  let dst ← IO.FS.readBinFile newFile
  let .ok h := Parse.parseHeader src | throw <| IO.userError "source header"
  let .ok h' := Parse.parseHeader dst | throw <| IO.userError "result header"
  let e := sourceFile src h
  let f := sourceFile dst h'
  require (decide (h=h') && e.sections.size == f.sections.size && e.phdrs.size == f.phdrs.size) "header or cardinality"
  let some pi := e.dynstrIdx | throw <| IO.userError "source string pool"
  let some di := e.dynamicIdx | throw <| IO.userError "source dynamic"
  let some p := e.dynstr | throw <| IO.userError "old string table"
  let some raw := e.dynamic | throw <| IO.userError "old dynamic"
  let some table := e.sections[pi]? | throw <| IO.userError "source pool section"
  let [load] := e.phdrs.toList.filter (fun ph =>
    ph.type == Layout.PhType.PT_LOAD && ph.vaddr.val ≤ table.addr.val &&
    table.addr.val+p.bytes.size ≤ ph.vaddr.val+ph.filesz.val &&
    ph.offset.val+table.addr.val == table.offset.val+ph.vaddr.val) | throw <| IO.userError "source pool mapping"
  let cut := load.offset.val + load.filesz.val
  let pos := Layout.roundUp cut (max 1 table.addralign.val)
  let addr := load.vaddr.val + load.filesz.val + pos - cut
  require (pi != di && h.shstrndx.toNat != pi && h.shstrndx.toNat != di) "source roles"
  require (raw.size > 0) "empty source table"
  let pool := (p.append "$ORIGIN/lib").1
  let .some stop := raw.back? | throw <| IO.userError "missing terminator"
  require (stop.tag == .null && stop.value == 0) "terminator or spare profile"
  let entries := Patchelf.Research.TypedDynamic.insert raw.pop (UInt64.ofNat addr)
    (UInt64.ofNat pool.bytes.size) .runpath (UInt64.ofNat p.bytes.size) stop
  for i in List.finRange e.sections.size do
    let o := e.sections[i]
    let some n := f.sections[i.val]? | throw <| IO.userError "missing section"
    let expected := if i.val == pi then SectionContent.strtab pool
      else if i.val == di then .dynamic entries else o.content
    require (decide (n.content=expected) && n.name == o.name) s!"payload or owner name at {i.val}"
  require (decide e.IsValid && decide f.IsValid) "production validity"
  IO.println s!"header/roles/all {e.sections.size} sections and names agree; source/result IsValid=true; dynamic={raw.size}->{entries.size}; pool={p.bytes.size}->{pool.bytes.size}"
