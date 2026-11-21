import TailSource
open Patchelf.Elf Patchelf.Elf.ClassView PageComparison

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view src)
    let pool ← IO.ofExcept (v.section src ".dynstr")
    let row := fun i => v.format.field src v.format.program (v.phBase i)
    let i ← IO.ofExcept (uniqueIndex (Array.range v.segments.size) (fun i =>
      let p := row i
      p .kind == 1 && p .offset ≤ pool.file.pos &&
        pool.file.pos+pool.file.len ≤ p .offset+p .fileSize) "source pool LOAD")
    let p := row i
    let virt := p .address + p .fileSize
    let extra := pool.file.len + "$ORIGIN/libs".toUTF8.size + 1
    for g in [4096,8192] do
      IO.println s!"{path}: owner={i} start={virt} bytes={extra} page={g} ready={qualifies v src i g virt extra ⟨virt,extra⟩}"
