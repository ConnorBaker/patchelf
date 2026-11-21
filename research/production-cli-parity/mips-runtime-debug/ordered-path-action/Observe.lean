import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
def inspect (src alternate : ByteArray) : Except String String := do
  let v ← view src
  let a ← v.dynamicStrings src
  let b ← (← view alternate).dynamicStrings alternate
  let old ← v.mipsRoles src false
  let text := "/nonexistent".toUTF8
  let output ← mipsPathMode v src text 29
  let w ← view output
  let target ← w.dynamicStrings output
  let fresh ← w.mipsRoles output false
  let wanted := setPathRefs 29 (some text)
  let normalize := fun (rs : Array (Nat × ByteArray)) =>
    (rs.filter (fun r => !pathTag r.1)) ++ (rs.filter (fun r => pathTag r.1))
  let counted := text.push 0 ++ "Q".toUTF8
  let index := (← v.section src ".dynstr").file.pos + 205
  let agreement := ((checkPathRoleRequest [a] [b] (some (15,text)) []).isOk, b==setPathRefs 15 (some text) a)
  return s!"refs ordered={a.map Prod.fst}/{b.map Prod.fst}, normalizedEqual={normalize a == normalize b}, normalizedCheck/orderedEffect={agreement}, linkedModeExact={target==wanted a}, tenMapped={old.map (·.2.length)}, loadedModeExact={fresh==old.map (fun r => (r.1,r.2.map fun (h,rs) => (h,wanted rs)))}, witnesses={old.map (fun s => s.2.map (fun (_,rs) => rs.map Prod.fst))}, countedMode={(mipsModePlan v src counted 29).isOk}, visibleSame={Patchelf.Elf.InterpSection.visible counted==text}, countedAtOriginal={(requestedCString src index counted).isOk}, finalLegacy={(retainMipsRoles src output none).isOk}"
def main (args : List String) : IO Unit := do
  let a ← IO.FS.readBinFile args[0]!
  let b ← IO.FS.readBinFile args[1]!
  IO.println (repr (inspect a b))
  let v ← IO.ofExcept (view a)
  IO.FS.writeBinFile args[2]! (← IO.ofExcept (mipsPathMode v a "/nonexistent".toUTF8 29))
