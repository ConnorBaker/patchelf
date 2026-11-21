import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView OrderedAdd
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected input")
  let b ← IO.FS.readBinFile file
  for (key,ns) in [("empty",[ByteArray.empty,"libfoo.so".toUTF8]),("leading-NUL",[⟨#[0,120]⟩,"libfoo.so".toUTF8]),("nul",[⟨#[102,0,111]⟩,"libfoo.so".toUTF8]),("large",[⟨Array.replicate 5000 97⟩,"libfoo.so".toUTF8])] do
    let direct := ClassView.addDynamicNeededBytes b ns 4096 false
    let compared := addForeign b b ns 4096 false true
    match direct,compared with
    | .error e,.error f => if e==f then IO.println s!"{key} {f}" else throw (IO.userError s!"changed errors: {e}, {f}")
    | _,_ => throw (IO.userError "unexpected admission")
  let mixed := [ByteArray.mk #[255,110], "libfoo.so".toUTF8]
  let out ← IO.ofExcept (addForeign b b mixed 4096 false true)
  let srcRoles ← IO.ofExcept ((← IO.ofExcept (view b)).stringRoles b pathStringTag)
  let dstRoles ← IO.ofExcept ((← IO.ofExcept (view out)).stringRoles out pathStringTag)
  unless dstRoles == srcRoles.map (addedDynamicStrings mixed) && dstRoles.length == 3 do
    throw (IO.userError "byte-valued name lost")
  IO.println "non-UTF8 kept in all three roles"
