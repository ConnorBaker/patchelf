import Patchelf.Elf.ClassPlacement
open Patchelf.Elf.ClassView

def main (paths : List String) : IO Unit := do
  for p in paths do
    let bytes ← IO.FS.readBinFile p
    let roles := observeRelocationSites bytes fun f addr t _ =>
      (t.role,t.kind,t.entrySize,t.relativeCount,t.records.data,t.relativeAddends,t.records.isEmpty || addr % f.word == 0)
    let sources : Except String (List (Nat × Nat × Array (Nat × Nat))) := do
      let v ← view bytes
      let some layers := v.i386Pages bytes | throw "needs ordered i386 pages"
      (← v.i386ProgramOrigins bytes layers).mapM fun o => do
        let (addr,rs) ← v.mappedDynamic bytes layers o
        pure (o,addr,rs.filter fun (k,_) => [7,8,9,17,18,19,20,23,2,35,36,37,0x6ffffff9,0x6ffffffa].contains k)
    IO.println s!"{(System.FilePath.mk p).fileName}: {repr (roles.map Prod.snd)} roots={repr sources}"
