import RelocationResources
import Patchelf.Elf.ClassPathSlot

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
  let ds ← IO.ofExcept (uniqueIndex v.sections (· == pool) "pool")
  let i ← IO.ofExcept (uniqueIndex v.segments (fun a => a.kind == 1 && a.file.pos == 0) "first LOAD")
  let some load := v.segments[i]? | throw (IO.userError "source LOAD")
  let payload := pool.file.bytes src ++ "$ORIGIN/lib".toUTF8.push 0
  let cut := load.file.pos+load.file.len
  let p : PathPlacement := ⟨ds,i,dyn.file,si,sz,rows.size,cut,cut,payload.size,pool.file.len,
    load.file.len+payload.size,29⟩
  match setClassPath src "$ORIGIN/lib".toUTF8 false none 4096 false with
  | .ok raw => IO.println s!"raw-equals-public={raw == dst}"
  | .error why => IO.println s!"raw-error={why}"
  for (file,label) in [(src,"source"),(dst,"target")] do
    let (f,tables) ← IO.ofExcept (runtimeRelocations file)
    for t in tables do
      IO.println (repr (label,f.word,t.role,t.kind,t.entrySize,t.relativeCount,t.records.size))
  for (role,lenTag) in [(7,8),(23,2)] do
    let a ← IO.ofExcept (index role)
    let b ← IO.ofExcept (index lenTag)
    let (va,n) := (rows[a]!.2,rows[b]!.2)
    let span ← IO.ofExcept (v.backing src va n)
    let placed ← IO.ofExcept (v.backingWith src.size (loadFields v src p) va n)
    IO.println (repr (role,va,n,span.pos,placed.pos,
      decide (RelocationClear v p payload span), decide (rangeRoom v src p payload (va,n))))
  IO.ofExcept (retainRuntimeRelocations src dst)
  IO.println "actual comparator accepted"
