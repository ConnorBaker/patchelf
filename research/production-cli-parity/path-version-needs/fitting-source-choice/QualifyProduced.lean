import Patchelf.CLI
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
deriving instance DecidableEq for Span
deriving instance DecidableEq for MappedPathSet.VersionSlot
def qualify (src path : ByteArray) (force : Bool) : Except String (Span × Nat × Nat × List Nat) := do
  let e := (← (parse src).mapError reprStr).elf
  let tv ← (Adapter.ofElfFile e).mapError reprStr
  let #[row] := (e.dynamic.getD #[]).filter (·.isRpathish) | throw "multiple or missing paths"
  let _ ← (requirePathPool src e).mapError reprStr
  need (!(e.dynstr.any (·.bytes.isEmpty) ||
    (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0)) &&
    tv.dynamic.isSome && !(e.sections.any (·.type == Elf.Layout.ShType.SHT_GNU_VERDEF)) &&
    (e.dynstr.bind (·.lookup row.value.toNat)) != some path) "ordinary source outside profile"
  let some (_,some slot) := exclusiveSlotAt? src e tv row none (some path) | throw "no authorized original range"
  need (path.size ≤ slot.stop && slot.tags == [if force then 15 else 29]) "tag change or growth"
  let some pool := e.dynstrIdx.bind (e.sections[·]?) | throw "missing pool"
  let index := row.value.toNat
  let some old := tv.dynstr.toTable.lookup index | throw "missing path"
  let generated ← MappedPathSet.versionSlot src ⟨pool.offset.val,pool.encodedSize⟩ index old path
  need (decide (slot = generated)) "source selections differ"
  return (slot.span,slot.stop,slot.reads.length,slot.tags)
def main (args : List String) : IO Unit := do
  let [file,request,mode] := args | throw (IO.userError "file request mode")
  let r := qualify (← IO.FS.readBinFile file) (← IO.FS.readBinFile request) (mode == "rpath")
  IO.println (reprStr r)
