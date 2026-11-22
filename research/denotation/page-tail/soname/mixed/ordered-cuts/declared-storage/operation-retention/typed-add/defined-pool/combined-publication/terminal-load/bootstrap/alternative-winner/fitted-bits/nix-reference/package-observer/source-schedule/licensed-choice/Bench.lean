import Caller
open Patchelf Elf ClassView StoredNeeded CLI SourceWindow Within

@[noinline] def policy (order : Nat) (file key : ByteArray) (i : Fin file.size) (old mask : UInt8)
    (allow : UInt8 → Bool) : Option UInt8 :=
  if order == 0 then pick file key i old mask allow
  else if order == 1 then (preferred file key i old mask).filter allow
  else
    let banned := FileByte.restrictions file.data key.data i
    (file[i] :: FileByte.bytes).find? (fun b => allow b && accepts banned old mask b)

@[noinline] def sample (order : Nat) (file key : ByteArray) (i : Fin file.size) (old mask : UInt8)
    (allow : UInt8 → Bool) (label : String) : IO (Option UInt8 × Nat) := do
  let start ← IO.monoNanosNow
  let result := policy order file key i old mask allow
  IO.println s!"{label} policy={order} {result}"
  let stop ← IO.monoNanosNow
  return (result,stop-start)

def once (src text key : ByteArray) (va : Nat) (mask : UInt8) (label : String) : IO Unit := do
  let (v,base,ws) ← IO.ofExcept (setup src text va)
  let some pos := (if h : base+31 < src.size then some (⟨base+31,h⟩ : Fin src.size) else none) | throw (IO.userError "bounds")
  let file := emit src ws
  let i : Fin file.size := ⟨pos,by simpa [file] using pos.isLt⟩
  let uses := reads src v base
  let old := src[pos]
  let allow b := decide (Licensed src (word i b::ws) uses)
  let banned := FileByte.restrictions file.data key.data i
  let ok := accepts banned old mask
  let choices := file[i] :: FileByte.bytes
  let count (p : UInt8 → Bool) := (choices.takeWhile (fun b => !(p b))).length
  let (outside,to_) ← sample 1 file key i old mask allow label
  let (inside,ti) ← sample 0 file key i old mask allow label
  let (flipped,tf) ← sample 2 file key i old mask allow label
  unless outside == inside && flipped == inside do throw (IO.userError "decision mismatch")
  let visits := min choices.length (count (fun b => ok b && allow b) + 1)
  let innerChecks := ((choices.take visits).filter ok).length
  IO.println s!"{label} words={ws.length} reads={uses.length} visits={visits} checks={innerChecks}/{if (preferred file key i old mask).isSome then 1 else 0}/{visits} ns={ti}/{to_}/{tf}"

def test : IO Unit := do
  let text := "$ORIGIN/new".toUTF8
  let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
  let cases := [("separated",482,191),("overlap",482,191),("separated",482,127),("overlap",482,127),
    ("separated",482,255),("overlap",482,255),("separated",482,0),("overlap",482,0),
    ("header",56,0),("header",58,0),("header",130857,0),("header",130890,0)]
  for (n,va,mask) in cases do
    let src ← IO.FS.readBinFile ("cases/" ++ n ++ ".so")
    once src text key va mask s!"{n}-{va}-{mask}"
#eval test
