import ModeObjectCapture
open Patchelf.Elf ClassView StoredNeeded
private def probe (b : ByteArray) := (do
  let s ← ModeWitness.acquire b "/nonexistent".toUTF8 29
  let c ← ModeVirtual.capture s
  c.worlds.mapM fun (page,ls,_) => do
    let some l := ls.find? (fun l => l.zeroVA.len>0 && l.hasFile) | throw "no file to BSS boundary"
    let addr := l.zeroVA.pos-8
    let ⟨bytes,_,_⟩ ← ModeObjects.protectedRead s.v b s.ws ls addr 9
    return (page,(s.v.runtimeOrigin (some ls) b addr 9).isOk,← initialOffset ls b.size addr,
      ← initialOffset ls b.size (addr+8),bytes) : Except String _)
#eval show IO Unit from do
  IO.println (repr (probe (← IO.FS.readBinFile (← IO.getEnv "MIPS_OBJECT_FREE").get!)))
