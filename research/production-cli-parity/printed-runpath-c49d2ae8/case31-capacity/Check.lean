import Patchelf.Elf.RuntimePathStop
open Patchelf.Elf Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let [input,operand] := args | throw (IO.userError "INPUT OPERAND")
  let src ← IO.FS.readBinFile input
  let text ← IO.FS.readBinFile operand
  let r ← IO.ofExcept (RuntimePathStop.read src)
  let f := r.head.v.format
  let size := StoredRunpath.scalarAt f src ⟨65072,8⟩
  IO.println s!"dyn={repr r.head.dyn.file} runtime={repr r.head.runtime} pool={repr r.runtimePool} size={size} text={text.size}"
  unless r.head.dyn.file == ⟨64872,464⟩ && r.head.runtime == ⟨64872,544⟩ &&
      r.runtimePool.len == 228 && size == 228 && text.size == 239 &&
      text.data.all (· != 0) do throw (IO.userError "case31 source mismatch")
  IO.println s!"DYNAMIC64872+544; DT_STRSZ@65072={size}; runtimePool={r.runtimePool.len}; requested={text.size}; NUL-free"
