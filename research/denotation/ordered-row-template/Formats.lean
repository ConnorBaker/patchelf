import ElfTheory.FirstPathPublication

open ElfTheory Editor Editor.Header

private def oldWordFits (src : ByteArray) (held : List Area) (width pos i : Nat) :=
  i < 256^width && (Word.requestAt pos i width).all (NeededPool.license src.size (fun j => src[j]?.getD 0)
    (fun j => !held.any (fun a => a.pos ≤ j && j < a.stop)))

/-- Test the actual occurrence selector against the independently enrolled EOF writer. -/
private def checkO32 (fixtures : System.FilePath) (arch : String) : IO Unit := do
  let src ← IO.FS.readBinFile (fixtures/("no-rpath-" ++ arch))
  let name := "/foo".toUTF8
  let some (o,pool) := FirstPath.original? src name | throw <| IO.userError s!"unavailable {arch}"
  let f := o.root.f
  let delta := (2*o.rows.dropLast.length+1)*f.width
  let pos := o.root.named.file.pos+delta
  let payload := pool.file.bytes src ++ name.push 0
  for j in [0:f.width] do
    let held : Area := ⟨pos+j,1⟩
    let addr : Area := ⟨o.root.runtime.va+delta+j,1⟩
    let eof := FirstPath.choose? src name [addr]
    let answer := Addition.assign src [held] f (fun _ => pos) [payload,payload,payload] 0 [.inr name]
    let seen := answer.map Subtype.val
    let expected := (f.encode pool.file.len f.width)[j]? == src[pos+j]?
    unless eof.isSome == expected && seen == (if expected then some [pool.file.len] else none) do
      throw <| IO.userError s!"{arch} original byte {pos+j} gives {seen}, writer {eof.isSome}"
    IO.println s!"{arch} byte {pos+j} accepts {expected}"

def main (args : List String) : IO Unit := do
  let [fixtures] := args | throw <| IO.userError "expected upstream no-rpath-prebuild directory"
  for arch in ["mips","mipsel"] do checkO32 fixtures arch
  let mut checks := 0
  let mut permitted := 0
  let mut different := 0
  for wide in [false,true] do
    for big in [false,true] do
      let f : Format := ⟨wide,big⟩
      let table := emit ⟨Array.replicate 260 0⟩ [(1,"x".toUTF8),(257,"x".toUTF8)]
      let source := f.encode 257 f.width
      unless Addition.resident? source [] f 0 [table,table] (fun _ => "x".toUTF8) == some 257 do
        throw <| IO.userError s!"lost preferred index 257 in format {wide},{big}"
      for size in [0,4,8,9] do
        let src : ByteArray := ⟨(Array.range size).map fun j => (j*42%256).toUInt8⟩
        for pos in [0,1,4,8,11] do
          for i in [0,1,42,257,65537,0x12345678,2^32,2^64] do
            for start in [0,1,3,4,5,8,11] do
              for len in [0,1,2,5,9] do
                let held : List Area := [⟨start,len⟩,⟨8,1⟩]
                let old := oldWordFits src held f.width pos i
                let actual := Addition.wordFits src held f pos i
                if big then
                  if old != actual then different := different+1
                else
                  checks := checks+1
                  if actual then permitted := permitted+1
                  unless old == actual do throw <| IO.userError s!"LE mismatch {size} {pos} {i} {start} {len}"
  IO.println s!"LE {checks} exact, {permitted} permitted, {checks-permitted} refused; {different} BE differences"
