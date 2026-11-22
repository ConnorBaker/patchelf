import Patchelf.CLI.Flags

open Patchelf Patchelf.Elf Patchelf.CLI

/-- Compare every position within the same typed placement and source checker. -/
def main (argv : List String) : IO Unit := do
  let [source, operand, destination] := argv | throw (IO.userError "expected source operand destination")
  let input ← IO.FS.readBinFile source
  let e := (← IO.ofExcept ((parse input).mapError parseErrorMessage)).elf
  let some rows := e.dynamic | throw (IO.userError "missing DYNAMIC")
  let some pool := e.dynstr | throw (IO.userError "missing string pool")
  let #[(_,index)] := rows.zipIdx.filter (·.1.isRpathish) | throw (IO.userError "expected a single path")
  let raw := operand.toUTF8
  let keep := rows.eraseIdxIfInBounds index
  let names := (pool.appendPathBytes raw).toTable
  let a : FlagArgs := { values := [("--set-rpath", .inr raw)] }
  for cut in [:keep.size] do
    let changed := keep.insertIdxIfInBounds cut ⟨.runpath, pool.bytes.size.toUInt64⟩
    let target := dynamicTableImage e changed (some names)
    let answer : Except String ByteArray := do
      let out ← moveOrdinaryPoolUsing input e raw (fun s => placedStringPool {} input e target s) true false
      let (bytes,_) ← pathOrNeededBytes a {} input out
      let reads := pathProgramReads input e
      if !reads.isEmpty then
        let parsed ← (parse bytes).mapError parseErrorMessage
        let restored ← restorePathProgramReadsIn reads parsed.elf bytes
        ClassView.need (restored == bytes) "ancillary read changed"
      checkMappedNotes e input bytes
      let _ ← (validateBytes bytes).mapError ValidateFailure.message
      return bytes
    match answer with
    | .error reason => IO.println s!"cut {cut} refused {reason}"
    | .ok bytes =>
      IO.println s!"cut {cut} accepted {bytes.size} bytes"
      IO.FS.writeBinFile (destination ++ "." ++ toString cut) bytes
