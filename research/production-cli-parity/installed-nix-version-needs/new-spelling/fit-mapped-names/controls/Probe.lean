import SlotEmit
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView MappedRequirements VersionSupport.PoolRecords Patchelf.Research.FreshPath
def observe (src text : ByteArray) : Except String (Array String) := do
  let some source ← pathNameSource src | throw "missing path name source"
  let mut lines := #[]
  for (page,roles) in source.worlds do
    for (r,ord) in roles.zipIdx do
      let #[(_,lo)] := r.rows.filter (fun row => row.1 == 15 || row.1 == 29) | throw "require single path"
      let some old := (StringTable.mk r.pool).lookup lo | throw "invalid path"
      let slot : VersionSupport.PoolRecords.Slot := ⟨lo,lo+old.size,text⟩
      need (lo+old.size < r.pool.size && text.size ≤ old.size) "request does not fit"
      let root ← dynamicValue r.rows 0x6ffffffe "ambiguous VERNEED" "missing VERNEED"
      let a := image source.view src r root
      let es ← demandRows source.view src r.layers r.rows r.pool
      let poolVA ← dynamicValue r.rows 5 "ambiguous pool" "missing mapped pool"
      let area ← source.view.runtimeOrigin (some r.layers) src poolVA r.pool.size
      let span : Span := ⟨area.pos+lo,old.size+1⟩
      let word := rewritePathRange (span.bytes src) 0 old.size text
      let kept := recordsOK source.view src [(span,word)] r root es
      let pass := slot.namesOK a es
      let mut every := true
      for e in es do
        need (e.reads.length == e.requirement.2.length+1) "coordinate count"
        for (area,i) in e.reads.zipIdx do
          let head := i == 0
          let field := if head then 4 else 8
          let raw ← a.read area.pos 16
          let orig ← source.view.runtimeOrigin (some r.layers) src area.pos 16
          let idx := source.view.format.read raw field 4
          let some name := a.pool.lookup idx | throw "invalid selected spelling"
          if head then
            need (area.pos == e.address && idx == e.providerIndex && name == e.provider) "provider disagreement"
          else
            let some aux := e.requirement.2[i-1]? | throw "missing aux"
            need (name == aux.2.2.2.1 && name == aux.2.2.2.2) "aux disagreement"
          let agreed := decide (NameAgreement r.pool text lo slot.stop idx name)
          need (slot.nameOK a area.pos field == agreed) "name qualification disagreement"
          every := every && agreed
          let overlap := idx ≤ slot.stop && lo ≤ idx+name.size
          lines := lines.push (String.intercalate "\t" [toString page,toString ord,toString field,toString area.pos,toString orig.pos,toString idx,toString name.size,toString lo,toString slot.stop,toString r.pool.size,toString overlap,toString agreed,toString pass,toString span.pos,toString kept])
      need (pass == every) "aggregate disagreement"
  return lines
def main (args : List String) : IO Unit := do
  let [src,req] := args | throw (IO.userError "source request-bytes")
  let lines ← IO.ofExcept <| observe (← IO.FS.readBinFile src) (← IO.FS.readBinFile req)
  for line in lines do IO.println line
