import StagedQualification
open Patchelf Elf ClassView Research.SourceStage

private def readSource (src : ByteArray) : Except String {v : View // view src = .ok v} :=
  match view src with
  | .ok v => .ok ⟨v,rfl⟩
  | .error e => .error e

private def witness (src : ByteArray) (text : String) : Except String String := do
  let parsed ← readSource src
  let v := parsed.val
  let f := v.format
  let pool ← v.section src ".dynstr"
  let dyn ← v.section src ".dynamic"
  let ds ← uniqueIndex v.sections (· == pool) "dynamic string pool"
  let rows ← f.rows src dyn.file
  let strtab ← uniqueIndex rows (fun r => r.1 == 5) "DT_STRTAB"
  let strsz ← uniqueIndex rows (fun r => r.1 == 10) "DT_STRSZ"
  let owners := v.segments.zipIdx.filterMap fun (seg,i) =>
    let ph := f.field src f.program (v.phBase i)
    if seg.kind == 1 && pool.addr ≥ ph .address &&
        pool.addr + pool.file.len ≤ ph .address + seg.file.len &&
        seg.file.pos + pool.addr == pool.file.pos + ph .address then some i else none
  let #[load] := owners | throw "ambiguous LOAD"
  let prog := f.field src f.program (v.phBase load)
  let cut := prog .offset + prog .fileSize
  let off := Layout.roundUp cut (max 1 (f.field src f.sectionTable (v.shBase ds) .alignment))
  let addr := prog .address + prog .fileSize + (off-cut)
  let size := (pool.file.bytes src ++ text.toUTF8.push 0).size
  let p : PathPlacement := ⟨ds,load,dyn.file,strtab,strsz,rows.size,off,addr,size,pool.file.len,
    prog .fileSize+(off+size-cut),29⟩
  let validate := fun placement => Qualification.onSource v src placement pool parsed.property
  let ⟨_geometryAndOwnership⟩ ← validate p
  let .error badOwner := validate {p with ds := ds+1} | throw "wrong section owner accepted"
  let .error badPool := validate {p with off := src.size} | throw "out-of-file pool accepted"
  return s!"source-geometry+section-placement=true;rows={rows.size};pool={ds};load={load};off={off};" ++
    s!"wrong-owner={badOwner};bad-destination={badPool}"

def main (args : List String) : IO Unit := do
  let [file,text] := args | throw (IO.userError "expected INPUT TEXT")
  let s ← IO.ofExcept (witness (← IO.FS.readBinFile file) text)
  IO.println s
