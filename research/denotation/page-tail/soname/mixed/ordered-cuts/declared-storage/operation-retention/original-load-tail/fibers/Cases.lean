import Fibers
import TailRepair
open Patchelf Elf ClassView StoredNeeded LoadTail TailFrame

private def samples (src b : ByteArray) (mode : ProgramTableUse) := do
  let (v,prior,_) ← world src mode 4096
  let (_,target,_) ← world b mode 4096
  let nested ← (intervals v src).mapM fun (s : Span) =>
    (List.range s.len).mapM fun j => do
      let x := s.pos+j
      return (x, ← initialOffset target b.size x, ← point src prior x)
  return nested.flatten

private def probe (src b : ByteArray) := do
  let main ← samples src b .linuxMain
  let opened ← samples src b .glibcOpened
  let demands := (main ++ opened).map Prod.snd
  let ws ← windows src b (← originalSpans src)
  let satisfies := fun (file : Nat → UInt8) =>
    demands.all (fun (k,v) => valueAt file k == v)
  let first := fun (xs : List (Nat × Option Nat × UInt8)) =>
    (xs.find? (fun (p : Nat × Option Nat × UInt8) => p.1==0x400800)).map Prod.snd
  return (demands.length, first main, first opened,
    satisfies (fun i => (demands.lookup (some i)).getD 0),
    satisfies (fun i => (byteAt b ws i).getD 0), (realize src b ws).isOk)

def main (args : List String) : IO Unit := do
  let src :: outputs := args | throw (IO.userError "source placements...")
  let b ← IO.FS.readBinFile src
  for path in outputs do
    IO.println s!"{path}: {repr (probe b (← IO.FS.readBinFile path))}"
  IO.println s!"missing: {repr (initialOffset [] 32 0)}"
  IO.println s!"zero agrees with 0 / 53: {valueAt (fun _ => 53) none == 0} / {valueAt (fun _ => 53) none == 53}"
