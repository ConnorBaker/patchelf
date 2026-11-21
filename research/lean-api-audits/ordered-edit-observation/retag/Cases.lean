import FromFile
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
  let h ← IO.ofExcept ((Parse.parseHeader src).mapError reprStr)
  let sh := Decode.decodeShdrs src h.shoff.val h.shnum.toNat
  let some di := sh.findIdx? (fun r => decide (r.type = Layout.ShType.SHT_DYNAMIC)) | throw (IO.userError "dynamic")
  let some raw := sh[di]? | throw (IO.userError "missing raw DYNAMIC")
  let some names := sh[h.shstrndx.toNat]? | throw (IO.userError "missing section names")
  let sectionNames := Decode.decodeStringTable src names.offset.val names.size.val
  let some pi := sh.findIdx? (fun r => sectionNames.lookup r.name.toNat == some ".dynstr".toUTF8)
    | throw (IO.userError "missing named .dynstr")
  let some rawPool := sh[pi]? | throw (IO.userError "missing .dynstr header")
  let cap := raw.size.val / 16
  let away := fun a k => a+k ≤ src.size && (a+k ≤ o+i*16 || o+i*16+8 ≤ a)
  let permissions := o == raw.offset.val && names.type == Layout.ShType.SHT_STRTAB &&
    rawPool.type == Layout.ShType.SHT_STRTAB && away 0 64 &&
    (List.range h.shnum.toNat).all (fun j => away (h.shoff.val+j*64) 64) &&
    away names.offset.val names.size.val && away rawPool.offset.val rawPool.size.val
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
    permissions && short && i<n && n<cap && o+n*16+16≤src.size && (List.range n).all (fun j => (atRow src o j).tag != .null) &&
    (atRow src o n).tag == .null
  let .bytes out ← IO.ofExcept ((flagPathResult {forceRpath:=true}
      ⟨ProgramEditSource.ofInput src parsed,none,none⟩ text).mapError (·.message))
    | throw (IO.userError "missing flag action bytes")
  let fresh ← IO.ofExcept ((parse out).mapError reprStr)
  let rr := ((List.range n).map (afterRow src o i)).toArray.push (atRow src o n)
  unless (fresh.elf.dynamic.map (·.map (fun d => (d.tag.encodeU64,d.value)))) == some (rr.map (fun d => (d.tag.encodeU64,d.value))) && out == Encoder.splice src (o+i*16) (Writer.writeU64 15) do
    throw (IO.userError "fresh typed rows or exact tag-only image differ")
  unless fresh.elf.dynamicIdx == some di && fresh.elf.dynstrIdx == some pi &&
      (fresh.elf.dynstr.map (·.bytes)) == some (Decode.decodeStringTable src rawPool.offset.val rawPool.size.val).bytes do
    throw (IO.userError "whole-image owner or pool changed")
  for k in [DynTag.runpath,DynTag.rpath,DynTag.needed] do
    unless Run.lastDynString fresh.elf k ==
        (rr.findRev? (·.tag == k)).bind (fun r => (Decode.decodeStringTable src rawPool.offset.val rawPool.size.val).lookup r.value.toNat) do
      throw (IO.userError "last occurrence differs from source prediction")
  let originalRoles ← IO.ofExcept (ClassView.pathNameSource src)
  if let some roles := originalRoles then
    let _ ← IO.ofExcept (PathOccurrences.check src roles text true out)
  unless eligible do throw (IO.userError "source conditions failed")
  let status ← runFlags ["--force-rpath","--set-rpath",spelling,"--output",outFile,file]
  unless status == 0 && (← IO.FS.readBinFile outFile) == out do throw (IO.userError "ordinary CLI bytes differ")
  IO.println s!"sourceEligible={eligible} verneedAbsent={e.verneedIdx.isNone} registeredRoles={originalRoles.isSome} i={i} active={n} capacity={cap}"
