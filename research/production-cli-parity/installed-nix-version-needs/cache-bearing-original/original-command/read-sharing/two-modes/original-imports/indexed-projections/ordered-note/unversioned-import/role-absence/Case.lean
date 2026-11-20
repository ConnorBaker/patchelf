import PolicyAbsent
open Patchelf.Elf ClassView MappedPathSet
private def openSource (file : String) : IO (ByteArray × PathNameSource) := do
  let bs ← IO.FS.readBinFile file
  let some s ← IO.ofExcept (pathNameSource bs) | throw (IO.userError "missing source")
  return (bs,s)
def main (args : List String) : IO Unit := do
  let [src,ordinary,forced] := args | throw (IO.userError "provide three fixture paths")
  let (original,s) ← openSource src
  for (label,file) in [("cached",src),("ordinary",ordinary),("forced",forced)] do
    let (bs,t) ← openSource file
    unless policies t == policies s do throw (IO.userError "numeric policy differs")
    let mut n := 0
    for (_,roles) in t.worlds do
      for r in roles do
        let c ← IO.ofExcept (t.view.runtimeNameCounts64 bs r.layers r.rows)
        let ts ← IO.ofExcept (t.view.observeRelocationRows bs (some r.layers) r.rows
          (fun f _ z _ => if z.kind == 7 then (relaNameUses64 f z.records z.role true).2 else #[]) false)
        let selected := ts.foldl (· ++ ·) #[]
        unless !AbsentVersym.has r.rows && r.uses.isEmpty && c.uses.isEmpty && c.jmprel > 0 &&
            selected.any (fun a => a.1 == 23 && a.2.1 == 1026 && a.2.2 > 0) do
          throw (IO.userError "unexpected version or relocation projection")
        if n == 0 then IO.println s!"{label}: JMPREL bound={c.jmprel} explicit import uses={repr selected.toList} elected uses={r.uses.size}"
        n := n+1
    unless n == 10 do throw (IO.userError "expected 10 roles")
    IO.println s!"{label}: checked={n} originalBytes={original.size} bytes={bs.size}"
