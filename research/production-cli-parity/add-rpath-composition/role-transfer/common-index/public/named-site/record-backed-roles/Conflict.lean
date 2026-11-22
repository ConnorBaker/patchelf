import FreshAdd
open Patchelf Elf ClassView StoredNeeded StoredMeaning StoredMapped RoleAppend
private def check (src : ByteArray) : Except String (List (String × Bool × Bool)) := do
  let ⟨_,q⟩ ← fromOriginal src "x".toUTF8
  let v := q.source.view
  let stride := v.format.dynamic.size
  for role in q.source.worlds.flatMap Prod.snd do
    let d := role.extent
    let ls := role.layers
    match he : v.runtimeOrigin (some ls) src d.pos (d.len/stride*stride) with
    | .ok _ => continue
    | .error _ =>
      let rows := planned role.rows q.code
      let origin := fun (i : Nat) => v.runtimeOrigin (some ls) src (d.pos+i*stride) stride
      let first ← origin 0
      let last ← origin rows.size
      let writes := fun (k : Slot) (p : Span) (value : UInt8) =>
        q.words ++ [(⟨(v.format.dynamic.locate k p.pos).pos,1⟩,⟨#[value]⟩)]
      let probes := [("plan",q.words),("live tag",writes .tag first 15),("live value",writes .value first 0),
          ("stop tag",writes .tag last 1),("stop value",writes .value last 231)]
      return probes.map fun (label,ws) =>
        let proven := (segmented src ws v ls d he rows).isOk
        let actual := (v.activeRuntimeRows (emit src ws) d.pos d.len (some ls)).toOption == some rows
        (label,proven,actual)
  throw "expected a split DYNAMIC"
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "one input required")
  IO.println (repr (← IO.ofExcept (check (← IO.FS.readBinFile file))))
