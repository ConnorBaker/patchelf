import EmptySet
open Patchelf Elf ClassView StoredNeeded CLI PoolAppend
private def test (src : ByteArray) (code : UInt8) (force : Bool) : Except String (Bool × String × String) := do
  let v ← view src
  let s ← setClassOsAbi v src code
  let ok ← Empty.capture s
  have _identity := Empty.identity ok force 4096
  let out ← setClassPath s .empty force none 4096 false
  need (out==src.set! 7 code) "empty result differs beyond ABI assignment"
  let showResult (r : Except String ByteArray) := match r with
    | .error e => e
    | .ok a => if a==s then "identity" else "changed"
  return (out==s,showResult (setClassPath s (ByteArray.mk #[0,120]) force none 4096 false),
    showResult (setClassPath s "$ORIGIN/libs".toUTF8 force none 4096 false))
private def run : IO Unit := do
  for name in ["I386_INPUT","I386_ONE"] do
    let some file ← IO.getEnv name | throw <| IO.userError name
    let src ← IO.FS.readBinFile file
    for code in [0,3] do for force in [false,true] do IO.println (name,code,force,← IO.ofExcept (test src code force))
#eval run
