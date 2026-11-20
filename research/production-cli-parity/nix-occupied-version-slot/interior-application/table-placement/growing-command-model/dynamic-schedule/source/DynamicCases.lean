import PlacedDynamic
import OriginalGap
open Patchelf Patchelf.Elf Patchelf.CLI Elf.Encoder FixedOrigin
open Patchelf.Research.TablePlacement

def test (src : ByteArray) : Except String String := do
  let text := ("/lib/" ++ String.ofList (List.replicate 200 'z')).toUTF8
  let h ← GrowRows.captureOriginal src text
  let r ← capture (some 4096) h.parsed.elf (h.resources.edited false)
  let some ds := (h.resources.edited false).dynstr | throw "missing edited pool"
  let some rows := (h.resources.edited false).dynamic | throw "missing edited rows"
  let expected := (syncDtStrsz rows ds.bytes.size.toUInt64).map (placedAddress h.parsed.elf (PlacedDynamic.backing r))
  let tape := fun rows : Array DynEntry => rows.map (fun row => (row.tag.encode,row.value))
  if r.placed.dynamic.map tape == some (tape expected) then pure () else throw "incorrect DYNAMIC schedule"
  let some note := h.parsed.elf.sections.find? (fun s => s.type == Layout.ShType.SHT_NOTE && s.encodedSize == 32)
    | throw "missing moved note for helper-only probe"
  let probe : DynEntry := ⟨.rela,note.addr.val.toUInt64⟩
  let custom := placedAddress h.parsed.elf (PlacedDynamic.backing r) probe
  let standard := syncDtAddrEntry (PlacedDynamic.backing r) probe
  if custom.value ≠ standard.value then pure () else throw "custom/default control failed to discriminate"
  let standardRows := (syncDtStrsz rows ds.bytes.size.toUInt64).map (syncDtAddrEntry (PlacedDynamic.backing r))
  return reprStr (rows.size,tape expected == tape standardRows,custom.value,standard.value)

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    IO.println s!"{path}: {repr (test src)}"
