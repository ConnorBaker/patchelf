import ReferenceCover
import Patchelf.Elf.PathBytes
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded NixReference

def main (args : List String) : IO Unit := do
  let [input,request,atPos,oldLen,keyText,expected] := args | throw (IO.userError "INPUT REQUEST POS OLDLEN HASH32 EXPECTED")
  let src ← IO.FS.readBinFile input
  let text ← IO.FS.readBinFile request
  let some pos := atPos.toNat? | throw (IO.userError "position")
  let some count := oldLen.toNat? | throw (IO.userError "length")
  let key := keyText.toUTF8
  if key.size != 32 then throw (IO.userError "not32")
  let span := Span.mk pos (count+1)
  let bytes := rewritePathRange (span.bytes src) 0 count text
  let ws := [(span,bytes)]
  let valid ← (if h : Licensed src ws [] then pure (PLift.up h)
    else throw (IO.userError "unlicensed planned write"))
  let cert ← IO.ofExcept (qualify src ws key [])
  have _actual :=  useful_absent valid.down cert.down
  let out := emit src ws
  let same := out == (← IO.FS.readBinFile expected)
  let live := "nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb".toUTF8
  let allowed := (starts bytes live).map (span.pos+·)
  let liveCert ← IO.ofExcept (qualify src ws live allowed)
  let present ← (if h : query bytes live = true then pure (PLift.up h)
    else throw (IO.userError "planned spelling lacks intended live hash"))
  have _live := planned_query (src := src) (ws := ws) (area := span) (bytes := bytes) (key := live) (by decide) valid.down (by simp [ws]) present.down
  have _allLive := fun p (hit : p ∈ starts out live) => emitted_covered valid.down liveCert.down hit
  let result := query out key
  let liveResult := query out live
  IO.println s!"source-only coverage qualified; halo={ (halo ws).length }; emitted-query={result}; exact-fitting-output={same}; intended-live-query={liveResult}; registered-live={allowed}"
  if result || !same || !liveResult then throw (IO.userError "finite replay mismatch")
