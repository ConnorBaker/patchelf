import TracedStoredRemoval
open ElfDenotation Growth LocalRoles RoleCore TracedPath RuntimeSymbolBindings
private def input (file : String) := Buffer.ofByteArray <$> IO.FS.readBinFile file
private def text (value : String) : IO Text := do
  let raw := value.toUTF8.data.toList
  if clean : ∀ b ∈ raw, b ≠ 0 then return ⟨raw,clean⟩ else throw (IO.userError "embedded NUL")
def main (args : List String) : IO Unit := do
  match args with
  | ["compose",file,value,middle,removed] =>
    let src ← input file
    let result ← IO.ofExcept (TracedPath.run src (← text value))
    let before ← IO.ofExcept (TracedPath.observe src)
    let after ← IO.ofExcept (TracedPath.observe result.removed.target)
    IO.FS.writeBinFile middle result.set.target.toByteArray
    IO.FS.writeBinFile removed result.removed.target.toByteArray
    IO.println s!"sourceUseful=true restored={decide (before=after)}"
  | ["set",file,value,output] =>
    let result ← IO.ofExcept (TracedPath.set (← input file) (← text value))
    IO.FS.writeBinFile output result.target.toByteArray
  | ["remove",file,output] =>
    let result ← IO.ofExcept (TracedPath.remove (← input file))
    IO.FS.writeBinFile output result.target.toByteArray
  | ["inspect",file] =>
    let src ← input file
    let c ← IO.ofExcept (TracedPath.capture src)
    IO.println s!"size={src.size} dynamic={c.runtime.owner.offset.val} rows={c.runtime.rows.length} null={slot c.runtime} symbols={c.layout.symbolIndex} pool={c.layout.poolIndex} poolOffset={c.layout.poolOffset} poolSize={c.layout.poolSize} support={c.support.length} safe16={decide (Safe c (slot c.runtime) 16)}"
  | _ => throw (IO.userError "compose INPUT TEXT MIDDLE REMOVED | set INPUT TEXT OUTPUT | remove INPUT OUTPUT | inspect INPUT")
