import PathlessRoute
open Patchelf Elf ClassView StoredNeeded I386Image PoolAppend CLI

private def check (src : ByteArray) (force : Bool) (code : UInt8) : Except String (Nat × Nat × String) := do
  let ⟨v,seen⟩ ← getRead (view src)
  let ⟨class_⟩ ← demand (src[4]?=some 1) "requires ELF32"
  have _originalNames := names_of_class seen class_
  let input ← setClassOsAbi v src code
  let text := "$ORIGIN/libs".toUTF8
  let tag := if force then 15 else 29
  let o ← original input text
  let q ← o.prepare tag 4096
  have _reached := q.dispatch o force
  let (_,out) ← do
    let via ← setClassPath input text force none 4096 false
    let called ← insertDynamicString input text tag false none 4096 false
    need (via==called) "output differs"
    pure ((),via)
  let err ← match setClassPath input text force none 8192 false,
                  insertDynamicString input text tag false none 8192 false with
    | .error a,.error b => do need (a==b) "diagnostic differs"; pure a
    | _,_ => throw "expected allocation refusal"
  match ← pathNameSource src with
  | some _ => throw "expected inactive narrow observer"
  | none => return (tag,out.size,err)
private def run : IO Unit := do
  let some file ← IO.getEnv "I386_INPUT" | throw (IO.userError "I386_INPUT required")
  let src ← IO.FS.readBinFile file
  for code in [0,3] do
    for force in [false,true] do IO.println (code,← IO.ofExcept (check src force code))
#eval run
