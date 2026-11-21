import Geometry
import License
import Intersection
import SpanTrial
open Patchelf.Elf ClassView StoredNeeded
def info (src : ByteArray) (ws : Words) (reads : List Span) := Id.run do
  let mut prior := 0
  let mut clipped := 0
  let mut whole := 0
  let mut pairs := 0
  let mut nonempty := 0
  for (s,b) in ws do
    for q in reads do
      pairs := pairs+1
      if !(s.pos+b.size ≤ q.pos || q.pos+q.len ≤ s.pos) then prior := prior+b.size
      if (Span.mk s.pos b.size).overlaps q then whole := whole+b.size
      let count := (min (s.pos+b.size) (q.pos+q.len)) - max s.pos q.pos
      if count != 0 then nonempty := nonempty+1
      clipped := clipped+count
  return (src.size,ws.length,reads.length,pairs,nonempty,prior,whole,clipped)
def run (label : String) (src : ByteArray) (ws : Words) (rs : List Span) (succeeds : Bool) : IO Unit := do
  let reference := LicenseTrial.write src ws rs
  for w in [SpanTrial.write,Overlap.write] do
    let other := w src ws rs
    let same := match reference,other with | .ok x,.ok y => x == y | .error e,.error f => e == f | _,_ => false
    unless same && reference.isOk == succeeds do throw (IO.userError label)
  IO.println s!"{label} {info src ws rs} {reference.isOk}"
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "zstd source")
  let src ← IO.FS.readBinFile path
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing roles")
  let (ws,rs) ← IO.ofExcept (MappedPathSet.moveWrites src roles "$ORIGIN/../lib".toUTF8 true)
  run "zstd" src ws rs true
  let n := 4096
  let buf := ByteArray.mk (Array.replicate n 7)
  let word : Words := [(⟨0,n⟩,buf)]
  let last := List.replicate 64 (Span.mk (n-1) 1)
  run "equal-tail" buf word last true
  run "conflict-tail" (buf.set! (n-1) 8) word last false
  run "empty-inside" buf word [⟨8,0⟩] true
  run "empty-outside" buf word [⟨n+1,0⟩] false
  run "two-writes-conflict" buf ((⟨n-1,1⟩,⟨#[8]⟩)::word) [] false
