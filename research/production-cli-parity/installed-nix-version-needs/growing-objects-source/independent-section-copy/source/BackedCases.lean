import BackedRetention
import GrowingPathSource
import OriginalGap
open Patchelf Patchelf.Elf Patchelf.CLI Elf.Encoder FileTrailer FixedOrigin
open Patchelf.Elf.ClassView
namespace FixedOrigin.Objects

def independentDemo (src : ByteArray) (mutation : String) : Except String String := do
  let opts : Options := {}
  let text := ("/lib/" ++ String.ofList (List.replicate 200 'z')).toUTF8
  let h ← GrowRows.captureOriginal src text
  let r ← Patchelf.Research.TablePlacement.capture opts.pageSize h.parsed.elf (h.resources.edited opts.forceRpath)
  let t := {r.placed with sections := r.placed.sections.map (fun sec =>
    match sec.content with
    | .raw kind ok bs =>
      if mutation == "note" && sec.type == Layout.ShType.SHT_NOTE && bs.size == 32 then
        {sec with content := .raw kind ok (bs.set! 20 (bs[20]!.xor 1))}
      else if mutation == "rela" && sec.type == Layout.ShType.SHT_RELA && bs.size ≥ 24 then
        {sec with content := .raw kind ok (bs.set! 20 (bs[20]!.xor 1))}
      else sec
    | .versym vs => if mutation == "versym" then {sec with content := .versym (vs.set! 4 2)} else sec
    | _ => sec)}
  let ⟨gap,g⟩ ← captureGap src h.parsed.elf t
  let m ← readView t
  let some before ← pathNameSource src | throw "missing original roles"
  let ⟨raw,_⟩ ← GrowingNames.captureEncoded m
  let ⟨filled,_⟩ ← GrowingNames.capture m src gap g.ordered g.oldFit g.clear
  let p := gap.start
  let n := gap.stop-gap.start
  let ⟨old⟩ ← Version.ensure (p+n ≤ src.size) "source gap bound"
  let ⟨room⟩ ← Version.ensure (p+n ≤ encodedFileSize t) "planned gap bound"
  let rawObjects ← rawNominal t raw
  let fillObjects ← filledNominal src t p n filled old room
  have _ := old
  have _ := room
  let first ← Independent.retained src (Independent.encoded m) before raw rawObjects
  let second ← Independent.retained src
    (Independent.filled m src gap g.ordered g.oldFit g.clear) before filled fillObjects
  return reprStr (first.value.1.length,second.value.1.length,
    rawObjects.objects.map (fun x => (x.table,x.symbol,x.file.map (fun s => (s.pos,s.len)),x.memory.pos)),
    second.value.2.map (fun w => (w.1,w.2.map (fun rs => (rs.1.length,rs.2.length)))))
end FixedOrigin.Objects

def main (args : List String) : IO Unit := do
  let mutation::inputs := args | throw (IO.userError "expected mutation and original sources")
  for path in inputs do
    let src ← IO.FS.readBinFile path
    IO.println s!"{path}: {repr (FixedOrigin.Objects.independentDemo src mutation)}"
