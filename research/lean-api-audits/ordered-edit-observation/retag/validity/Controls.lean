import Joined
open Patchelf Patchelf.Elf Patchelf.CLI OrderedRetag

def main (args : List String) : IO Unit := do
  let [input,spelling] := args | throw (IO.userError "expected source and spelling")
  let b ← IO.FS.readBinFile input
  let h ← IO.ofExcept ((Parse.parseHeader b).mapError reprStr)
  let ss := Decode.decodeShdrs b h.shoff.val h.shnum.toNat
  match parse b with
  | .error why => IO.println s!"source parse failed {repr why}"
  | .ok pe =>
    let e := pe.elf
    let some di := e.dynamicIdx | throw (IO.userError "no table")
    let some rows := e.dynamic | throw (IO.userError "no rows")
    let some i := (ShrinkPath.occurrences rows.zipIdx (fun r => r.1.tag.encodeU64.toNat) Prod.snd).1
      | throw (IO.userError "no path")
    let some table := ss[di]? | throw (IO.userError "bad dynamic owner")
    let a := table.offset.val
    let pos := a+i*16
    let away := fun a n => a+n ≤ b.size && (a+n ≤ pos || pos+8 ≤ a)
    let permitted := pos+8 ≤ b.size && away 0 64 &&
      (List.range h.phnum.toNat).all (fun j => away (h.phoff.val+j*56) 56) &&
      (List.range h.shnum.toNat).all (fun j => away (h.shoff.val+j*64) 64) &&
      ss.zipIdx.all (fun (s,j) => j==di || s.type == Layout.ShType.SHT_NOBITS ||
        s.size.val==0 || away s.offset.val s.size.val)
    let before := layoutAlreadyValid e && decide e.ptInterpAgreement && decide e.ptDynamicAgreement &&
      decide e.segmentCongruence && decide e.sectionFileInSomePtLoad
    let n := rows.size-1
    let old := ((List.range n).map (atRow b a)).toArray.push (atRow b a n)
    let tied := old.map DynEntry.write == rows.map DynEntry.write
    let status := flagPathResult {forceRpath:=true} ⟨ProgramEditSource.ofInput b pe,none,none⟩ spelling.toUTF8
    match status with
    | .ok (.bytes out) =>
      let target := validateBytes out
      if before && permitted && tied then
        unless target.isOk && out == Encoder.splice b pos (Writer.writeU64 15) do
          throw (IO.userError "actual candidate differs from the prediction")
      IO.println s!"support={permitted} originalValidation={before} sourceRows={tied} validateBytes={repr target}"
    | _ => IO.println s!"support={permitted} originalValidation={before} sourceRows={tied} ordinaryStageRefused"
