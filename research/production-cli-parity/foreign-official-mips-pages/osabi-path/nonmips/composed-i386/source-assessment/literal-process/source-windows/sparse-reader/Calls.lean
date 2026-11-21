import PublicationResources
open Patchelf Elf ClassView StoredNeeded I386Image PoolAppend
private def short (r : Except String α) := match r with | .ok _ => "ok" | .error e => e
private def inspect (input : ByteArray) (p : Model) : IO Unit := do
  let ⟨g⟩ ← IO.ofExcept p.enroll
  let actual := (noRuntimeCache p.out.size).run p.out
  let extents := actual.toOption.map (fun (_,ss) => (ss.length,(ss.map Span.len).sum))
  IO.println (short (p.cacheReads input g), short actual, extents)
private def test : IO Unit := do
  let input ← IO.FS.readBinFile (← IO.getEnv "I386_INPUT" <&> (·.get!))
  let o ← IO.ofExcept (original input "$ORIGIN/libs".toUTF8)
  let q ← IO.ofExcept (o.prepare 29 4096)
  let p := q.stage.model o
  inspect input p
  for i in [348,1212] do
    inspect input {p with ws := (⟨i,1⟩,ByteArray.mk #[input[i]!.xor 1])::p.ws}
  let v ← IO.ofExcept (view input)
  let some sec := v.sections[v.names]? | throw (IO.userError "missing names")
  let name := ".note.nixos.ldcache".toUTF8.push 0
  inspect input {p with ws := (⟨sec.file.pos+1,name.size⟩,name)::p.ws}
#eval test
