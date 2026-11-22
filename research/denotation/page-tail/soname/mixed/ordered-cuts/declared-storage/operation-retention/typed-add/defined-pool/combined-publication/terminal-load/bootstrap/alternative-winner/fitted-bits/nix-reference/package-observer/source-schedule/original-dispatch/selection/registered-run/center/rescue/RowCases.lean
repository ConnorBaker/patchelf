import WindowPolicy
open Patchelf Elf ClassView CLI
def main (argv : List String) : IO UInt32 := do
  let [flag,file,dest,tx,k,address,bits] := argv | return 2
  let va := address.toNat!
  let mask := bits.toNat!.toUInt8
  let key := k.toUTF8
  let src ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing original roles")
  let pe ← IO.ofExcept ((parse src).mapError fun _ => "parse")
  let (ws,frame,spans) ← IO.ofExcept (originalStoredRows src tx.toUTF8 pe.elf s)
  let template ← IO.ofExcept (DynamicRows.write src ws frame)
  let reg := SourceWindow.observers va mask key
  let offer := windowChoice va mask key
  let verdict := match offer src tx.toUTF8 template spans with
    | none => "decline"
    | some none => "rows"
    | some (some (p,b)) => s!"byte {p.val.val}={b}"
  IO.println (reprStr (verdict, checkFileContext {consumers:=reg} src template))
  let args := (if flag == "preserve" then ["--no-clobber-old-sections"] else []) ++ ["--set-rpath",tx,"--output",dest,file]
  runFlags args false (fun _ => reg) (fun _ => some offer)
