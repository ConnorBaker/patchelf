import Retag
open Patchelf Patchelf.Elf Patchelf.CLI OrderedRetag

def main (args : List String) : IO Unit := do
  let [file,outFile,spelling] := args | throw (IO.userError "original and output required")
  let src ← IO.FS.readBinFile file
  let parsed ← IO.ofExcept ((parse src).mapError reprStr)
  let e := parsed.elf
  let text := spelling.toUTF8
  let some rows := e.dynamic | throw (IO.userError "missing dynamic")
  let some pool := e.dynstr | throw (IO.userError "missing pool")
  let some ds := e.dynamicIdx.bind (e.sections[·]?) | throw (IO.userError "missing section")
  let some strings := e.dynstrIdx.bind (e.sections[·]?) | throw (IO.userError "missing pool owner")
  let (some i,_) := ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd false
    | throw (IO.userError "missing election")
  let some row := rows[i]? | throw (IO.userError "bad selected index")
  let o := ds.offset.val
  let n := rows.size-1
  let cap := ds.encodedSize / 16
  let fallback := match Adapter.ofElfFile e with
    | .error _ => true
    | .ok v =>
      match exclusiveSlotAt? src e v row none (some text) with
      | none => true
      | some ((lo,hi),none) =>
        let pos := strings.offset.val+lo
        let word := o+i*16
        hi == lo+text.size && pos+text.size < src.size && (word+8 ≤ pos || pos+text.size < word) &&
          (List.range text.size).all (fun k => src[pos+k]? == text[k]?) && src[pos+text.size]? == some 0
      | _ => false
  let short := e.verneedIdx.isNone || fallback
  let eligible := (requirePathPool src e).isOk && !e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) &&
    (rows.filter (·.isRpathish)).size > 1 && row.tag == .runpath && pool.lookup row.value.toNat == some text &&
    short && i<n && n<cap && o+n*16+16≤src.size && (List.range n).all (fun j => (atRow src o j).tag != .null) &&
    (atRow src o n).tag == .null
  let .bytes out ← IO.ofExcept ((flagPathResult {forceRpath:=true}
      ⟨ProgramEditSource.ofInput src parsed,none,none⟩ text).mapError (·.message))
    | throw (IO.userError "missing flag action bytes")
  let fresh ← IO.ofExcept ((parse out).mapError reprStr)
  let rr := ((List.range n).map (afterRow src o i)).toArray.push (atRow src o n)
  unless (fresh.elf.dynamic.map (·.map (fun d => (d.tag.encodeU64,d.value)))) == some (rr.map (fun d => (d.tag.encodeU64,d.value))) && out == Encoder.splice src (o+i*16) (Writer.writeU64 15) do
    throw (IO.userError "fresh typed rows or exact tag-only image differ")
  let originalRoles ← IO.ofExcept (ClassView.pathNameSource src)
  if let some roles := originalRoles then
    let _ ← IO.ofExcept (PathOccurrences.check src roles text true out)
  unless eligible do throw (IO.userError "source conditions failed")
  let status ← runFlags ["--force-rpath","--set-rpath",spelling,"--output",outFile,file]
  unless status == 0 && (← IO.FS.readBinFile outFile) == out do throw (IO.userError "ordinary CLI bytes differ")
  IO.println s!"sourceEligible={eligible} verneedAbsent={e.verneedIdx.isNone} registeredRoles={originalRoles.isSome} i={i} active={n} capacity={cap}"
