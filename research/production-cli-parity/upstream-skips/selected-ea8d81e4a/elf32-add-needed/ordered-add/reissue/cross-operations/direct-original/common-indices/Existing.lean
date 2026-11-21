import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView StoredNeeded OrderedAdd
theorem pathIndex_find (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) (goals : Array ByteArray) :
    PathIndex.choose sites text site goals =
    (site.old :: List.range (min site.pool.bytes.size (256^site.field.len))).find?
      (fun n => PathIndex.fits sites text site.field n goals) := by
  cases h : PathIndex.fits sites text site.field site.old goals <;> simp [PathIndex.choose,h]
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let some q := dependencyCursor src | throw (IO.userError "no cursor")
    let v ← IO.ofExcept (view src)
    let some ls := v.i386Pages src | throw (IO.userError "no mapping")
    let rs ← IO.ofExcept (v.activeRuntimeRows src q.pos q.len (some ls))
    let ns ← IO.ofExcept (mappedNames src ls rs)
    let bounded := v.mappedPool src ls rs >>= fun (_,bytes) => ns.mapM fun (i,_) =>
      match (StringTable.mk bytes).lookup i with
      | none => Except.error "outside bounded string table"
      | some name => Except.ok name
    IO.println s!"{file} fixed indices {repr (ns.map Prod.fst)}; whole pool {repr (bounded.map (·.map String.fromUTF8!))}"
    match (select src.size).run src with
    | .error why => IO.println s!"declared select {why}"
    | .ok (((_,ss),_),_) =>
      for s in ss.filter (!·.version) do
        let goal := "libfoo.so".toUTF8
        IO.println s!"declared Site word={s.word.pos} choose foo={repr (s.choose (goal,goal))}"
