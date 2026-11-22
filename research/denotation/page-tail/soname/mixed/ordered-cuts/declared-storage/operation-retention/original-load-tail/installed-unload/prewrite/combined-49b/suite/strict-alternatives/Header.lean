import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView MappedPathSet
def main (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile (args[0]!++"/source")
  let raw ← IO.FS.readBinFile (args[0]!++"/output")
  let alt ← IO.ofExcept (moveSectionDirectory src raw)
  let d ← IO.ofExcept (InitialLoadTail.fromImage src)
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source roles")
  let v ← IO.ofExcept (view alt)
  IO.println s!"tails={repr (InitialLoadTail.retain d v alt)} typed={repr (checkTypedAddition src s ["libc.so.6".toUTF8] alt)}"
  let range := fun (b : ByteArray) => ((view b).toOption.bind (·.segments.find? (·.kind == 0x60012345))).map (fun seg => seg.file.bytes b |>.data)
  IO.println s!"declared={repr (range src)} -> {repr (range alt)}"
