import Instance
open Patchelf Elf ClassView PoolAppend PrefixFamily
def checkInputs : IO Unit := do
  let some path ← IO.getEnv "INPUT_ELF" | throw (IO.userError "missing original")
  let orig ← IO.FS.readBinFile path
  for (description, src) in [("original",orig), ("RW LOAD p_memsz 293",orig.set! 168 37)] do
    let admitted := match certificate src with | .ok _ => "ok" | .error e => e
    IO.println s!"{description} certificate {admitted}"
    for n in [2, 2684, 2685, 2686] do
      let raw := ByteArray.mk ((Array.replicate n (255 : UInt8)).set! 1 0)
      let o ← IO.ofExcept (original src raw)
      for tag in [15,29] do
        let actual := match o.prepare tag 4096 with
          | .ok q => s!"delta {q.stage.delta}"
          | .error e => e
        IO.println s!"{description} {n} {tag} {actual}"
#eval checkInputs
