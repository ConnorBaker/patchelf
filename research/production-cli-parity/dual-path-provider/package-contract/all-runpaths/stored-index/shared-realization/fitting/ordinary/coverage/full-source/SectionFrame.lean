import CertifiedFile

open Patchelf Patchelf.Elf Patchelf.CLI ClassView StoredNeeded
open PackageRpath.Ordinary CanonicalFitting OriginalComparison.ModeImage

private def denied (src : ByteArray) : Except String (List String) := do
  let pe ← (parse src).mapError reprStr
  let text := "$ORIGIN/../lib".toUTF8
  let ⟨s,_⟩ ← select opts src text pe.elf
  let ws := OrdinaryRetained.fields s src text
  let h ← (Parse.parseHeader src).mapError reprStr
  let e := original src h
  let mut res := []
  for (sh,i) in (rows src h).toList.zipIdx do
    if some i != e.dynamicIdx && some i != e.dynstrIdx && !(decide (Licensed src ws [field sh])) then
      let span := field sh
      let overlaps := ws.filter (fun w => span.overlaps w.1)
      res := s!"index={i},type={reprStr sh.type},offset={span.pos},length={span.len},fileSize={src.size},overlappingWrites={overlaps.length}" :: res
  return res.reverse

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile ⟨path⟩
    IO.println (String.intercalate "\t" (path :: (← IO.ofExcept (denied src))))
