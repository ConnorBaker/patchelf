import LayoutCommit
open Patchelf Elf ClassView StoredPolicy Encoder LayoutOS FixedOrigin.OS

private def observations (src raw : ByteArray) (e : ElfFile) (mode : String) : Bool :=
  if mode=="wire" then
    match sourceLayout src raw e, osPathPayloads src with
    | .ok z,.ok a => (osPathPayloads z.val.1).toOption.any (fun b => a==b)
    | _,_ => false
  else (fromOriginal src raw e).isOk

private def processMemory : IO (List String) := do
  return ((← IO.FS.readFile "/proc/self/status").splitOn "\n").filter fun s =>
    s.startsWith "VmRSS:" || s.startsWith "VmHWM:"

def main (args : List String) : IO Unit := do
  let [srcPath,mode] := args | throw (IO.userError "source mode")
  let src ← IO.FS.readBinFile srcPath
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let raw := "$ORIGIN/../lib".toUTF8
  let answer ← IO.mkRef false
  let timed (obs : IO Bool) := do
    let before ← processMemory
    let a ← IO.monoNanosNow
    answer.set (← obs)
    let elapsed := (← IO.monoNanosNow)-a
    IO.println s!"{← answer.get} {elapsed}"
    IO.println (repr before)
    IO.println (repr (← processMemory))
  if mode=="wire-shared" || mode=="projection-shared" then
    let t := (← IO.ofExcept (originalTable src raw e)).val
    let expected := values (← IO.ofExcept (osPathPayloads src))
    let inputs ← IO.mkRef (t,expected)
    timed do
      let (table,before) ← inputs.get
      let current := if mode=="wire-shared" then
        (osPathPayloads (encodeBody table)).map values
        else forecast table
      return current.toOption==some before
  else
    let inputs ← IO.mkRef (src,e)
    timed do
      let (file,original) ← inputs.get
      return observations file raw original mode
