import GroupNine
open Patchelf Elf ClassView StoredNeeded
def nineGroupCase (src text : ByteArray) (code : UInt8) (tag : Nat) (mode : tag=15 ∨ tag=29) := do
 let h ← OsAbiCheck.resource src code
 let s ← ModeWitness.acquire (src.set! 7 code) text tag
 let c ← ModeVirtual.capture s
 let _ ← GroupNine.original h s c mode
 return c.worlds.length

def runGroup (p : String) : IO Unit := do
  let b ← IO.FS.readBinFile p
  for code in ([9,3,0] : List UInt8) do
    for force in [false,true] do
      let tag := if force then 15 else 29
      let res := nineGroupCase b "/nonexistent".toUTF8 code tag (by cases force <;> simp [tag])
      IO.println s!"{System.FilePath.fileName p} {code} {tag}: {repr res}"
