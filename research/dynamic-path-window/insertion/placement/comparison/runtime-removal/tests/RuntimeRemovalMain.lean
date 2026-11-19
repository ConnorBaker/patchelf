import RuntimeTrailingRemoval
open ElfDenotation Growth RuntimeTrailingRemoval

def projection (payload : SharedDynamicFormat.Payload) :=
  (payload.rows.map (fun r => (r.1.val,r.2.1.val)),
    (payload.pool.address,payload.pool.offset,payload.pool.size),
    payload.entries.map (fun e => (e.row.1.val,e.row.2.1.val,e.text.map Subtype.val)))

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "INPUT OUTPUT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let before ← IO.ofExcept (runtime src)
  let dst ← IO.ofExcept (remove src)
  let after ← IO.ofExcept (runtime dst)
  let expected : SharedDynamicFormat.Payload := ⟨before.rows.filter retained,before.pool,
    before.entries.filter (retained ·.row)⟩
  unless projection after == projection expected do throw (IO.userError "runtime meaning differs")
  IO.FS.writeBinFile output dst.toByteArray
  IO.println s!"sameSize={src.size==dst.size};runtimeMeaning=true"
