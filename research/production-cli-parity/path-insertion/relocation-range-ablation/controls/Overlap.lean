import RelocationResources

open Patchelf Elf Elf.ClassView Research.SourceStage

def main (args : List String) : IO Unit := do
  let [s,t] := args | throw (IO.userError "source and target required")
  let src ← IO.FS.readBinFile s
  let dst ← IO.FS.readBinFile t
  let v ← IO.ofExcept (view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let rows ← IO.ofExcept (v.format.rows src dyn.file)
  let index := fun tag => uniqueIndex rows (fun r => r.1 == tag) "tag"
  let si ← IO.ofExcept (index 5)
  let sz ← IO.ofExcept (index 10)
  let jmp ← IO.ofExcept (index 23)
  let len ← IO.ofExcept (index 2)
  let ds ← IO.ofExcept (uniqueIndex v.sections (· == pool) "pool")
  let i ← IO.ofExcept (uniqueIndex v.segments (fun a => a.kind == 1 && a.file.pos == 0) "first LOAD")
  let some load := v.segments[i]? | throw (IO.userError "source LOAD")
  let payload := pool.file.bytes src ++ "$ORIGIN/lib".toUTF8.push 0
  let cut := load.file.pos+load.file.len
  let p : PathPlacement := ⟨ds,i,dyn.file,si,sz,rows.size,cut,cut,payload.size,pool.file.len,
    load.file.len+payload.size,29⟩
  let (va,n) := (rows[jmp]!.2, rows[len]!.2)
  let span ← IO.ofExcept (v.backing src va n)
  IO.println s!"PLT VA={va} file={span.pos} size={n} clear={decide (RelocationClear v p payload span)} rangeRoom={decide (rangeRoom v src p payload (va,n))}"
  IO.ofExcept (retainRuntimeRelocations src dst)
