import Patchelf.CLI
open Patchelf Patchelf.Elf ClassView Patchelf.CLI
def fields (s : MappedPathSet.VersionSlot src) :=
  (s.stop,s.span.pos,s.span.len,s.bytes.data,s.reads.map fun r => (r.pos,r.len),s.tags)
def main (args : List String) : IO Unit := do
  let dest :: files := args | throw (IO.userError "output sources...")
  for file in files do
    let src ← IO.FS.readBinFile file
    let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
    let tv ← IO.ofExcept ((Adapter.ofElfFile e).mapError reprStr)
    let some row := (e.dynamic.getD #[]).find? (·.isRpathish) | throw (IO.userError "missing path")
    let some sec := e.dynstrIdx.bind (e.sections[·]?) | throw (IO.userError "missing DYNSTR")
    let i := row.value.toNat
    let some old := tv.dynstr.toTable.lookup i | throw (IO.userError "old")
    for n in [0,34,35,36,39,40,41,42] do
      let path := ByteArray.mk (Array.replicate n 121)
      let a := MappedPathSet.versionSlot src ⟨sec.offset.val,sec.encodedSize⟩ i old path
      let b := exclusiveSlotAt? src e tv row none (some path)
      let c := replacePathRowsBytes {forceRpath := true} src e path
      let inverse := exclusiveSlotAt? src e tv row none none
      if let .ok (.bytes out) := c then
        let name := ((System.FilePath.mk file).fileName.getD "object") ++ "-" ++ toString n
        IO.FS.writeBinFile ((System.FilePath.mk dest) / name) out
      let d := match c with
        | .ok (.bytes out) => reprStr (out.size, out.extract 2629 2671 |>.data)
        | .ok _ => "other"
        | .error err => err.message
      IO.println (reprStr (file,n,a.map fields,b.map (fun (k,s) => (k,s.map fields)),inverse.isSome,d))
