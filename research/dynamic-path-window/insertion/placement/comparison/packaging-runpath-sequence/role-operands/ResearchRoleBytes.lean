import RoleWire
open ElfDenotation Growth TypedRelocations RuntimeRoles
def main (args : List String) : IO Unit := do
  let [file,dest] := args | throw (IO.userError "ELF OUTPUT-PREFIX")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let v ← IO.ofExcept (capture src)
  for (tag,payload) in [(7,RoleOperands.wire v.main),(23,RoleOperands.wire v.plt)] do
    if let some bs := payload then IO.FS.writeBinFile (dest ++ toString tag) bs
  IO.println s!"JMPREL addends={repr (v.plt.map fun r => r.rows.map fun row => row.addend.toInt)}"
