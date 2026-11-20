import TableRoom
import Patchelf.CLI.PathOccurrences
import Patchelf.CLI.PathRows
import Patchelf.Elf.FileTrailer
open Patchelf Patchelf.Elf Patchelf.CLI

namespace FixedOrigin

inductive TablePolicy where
  | compact
  | keepGrown
  | original

/-- Realize one growing, nonempty RUNPATH on a sole path row without VERDEF. -/
def placement (src text : ByteArray) (e : ElfFile) (policy : TablePolicy := .compact) : Except String ByteArray := do
  if text.isEmpty || text.data.contains 0 then throw "expected a nonempty path"
  if e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) then throw "version definitions present"
  requirePathPool src e |>.mapError reprStr
  let some pool := e.dynstr | throw "missing pool"
  let some rows := e.dynamic | throw "missing rows"
  let #[(d,i)] := rows.zipIdx.filter (fun (row,_) => row.isRpathish) | throw "expected one path"
  if d.tag != .runpath then throw "expected RUNPATH"
  let some old := pool.lookup d.value.toNat | throw "missing original text"
  if text.size ≤ old.size then throw "expected growth"
  let v ← (Adapter.ofElfFile e).mapError reprStr
  let slot := exclusiveSlotAt? src e v d none (some text)
  if slot.any (fun ((lo,hi),_) => text.size ≤ hi-lo) then throw "fits original slot"
  let initial := slot.elim pool.bytes fun ((lo,hi),_) => rewritePathRange pool.bytes lo hi text
  let strings := ((StringTable.mk initial).appendPathBytes text).toTable
  let rows := rows.set! i {d with value := initial.size.toUInt64}
  let dynamic := Adapter.applyOpt e e.dynamicIdx (some rows) .dynamic
  let edited := Adapter.applyOpt dynamic e.dynstrIdx (some strings) .strtab
  let growth := edited.sections.mapIdx fun i _ => e.dynstrIdx == some i
  let sync := fun target => syncDtAddrTagsInFile target (placedAddress e target)
  let out ← match policy with
    | .compact => pure (encodeWithTable none edited (some growth) sync)
    | .keepGrown =>
      let input := syncDtStrszInFile edited
      let grown := growEOFWith none input (some growth) true
      pure (encodeBody (RelocateSymbols.apply input (sync grown)))
    | .original => originalTable e edited
  let restored ← FileTrailer.restore src e (FileTrailer.split src e) out
  let some roles ← ClassView.pathNameSource src | throw "missing source roles"
  let result ← PathOccurrences.check src roles text false restored
  if !(validateBytes result).isOk then throw "invalid output"
  return result
end FixedOrigin

def main (args : List String) : IO Unit := do
  let (policy, operands) := match args with
    | "--keep-grown-table" :: rest => (FixedOrigin.TablePolicy.keepGrown, rest)
    | "--original-table" :: rest => (.original, rest)
    | _ => (.compact, args)
  let [file, path, ordinary, dst] := operands | throw (IO.userError "original, path, ordinary output, destination")
  let source ← IO.FS.readBinFile file
  let e := (← IO.ofExcept ((parse source).mapError reprStr)).elf
  let target ← IO.ofExcept (FixedOrigin.placement source path.toUTF8 e policy)
  let reference := (← IO.ofExcept ((parse (← IO.FS.readBinFile ordinary)).mapError reprStr)).elf
  let reached := (← IO.ofExcept ((parse target).mapError reprStr)).elf
  unless (reference.dynstr.map (·.bytes)) == (reached.dynstr.map (·.bytes)) do
    throw (IO.userError "dynamic string pools differ")
  let oldPrograms ← IO.ofExcept (FixedOrigin.programPayloads source e)
  let newPrograms ← IO.ofExcept (FixedOrigin.programPayloads target reached)
  unless oldPrograms == newPrograms do throw (IO.userError "registered program payloads differ")
  IO.FS.writeBinFile dst target
