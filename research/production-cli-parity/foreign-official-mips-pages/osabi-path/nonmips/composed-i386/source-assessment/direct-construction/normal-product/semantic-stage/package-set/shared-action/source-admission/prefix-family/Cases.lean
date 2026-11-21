import Acquire
open Patchelf Elf ClassView PoolAppend PrefixFamily
def cases : IO Unit := do
  let some file ← IO.getEnv "PREFIX_INPUT" | throw (IO.userError "missing original")
  let src ← IO.FS.readBinFile file
  let o ← IO.ofExcept (original src ByteArray.empty)
  for limit in [2685,2686,4021,4022] do
    match acquire o limit with
    | .error why => IO.println s!"limit={limit} declined: {why}"
    | .ok _ => IO.println s!"limit={limit} acquired; {o.words 4096 |>.length} assignments"
  for (n,b) in [(1,0),(2685,97),(2685,0),(2686,98),(4021,97),(4022,97)] do
    let input := ByteArray.mk (Array.replicate n b)
    let t ← IO.ofExcept (original src input)
    let p := t.prefix 4096
    let tail := checkTailPages t.v src t.load 4096 ⟨t.virtualEnd,t.area.len⟩ t.virtualEnd t.area.len
    let shift := match p with | .ok x => s!"{x.d}" | .error e => e
    IO.println s!"n={n} b={b} prefix={shift} tail={repr tail}"
#eval cases
