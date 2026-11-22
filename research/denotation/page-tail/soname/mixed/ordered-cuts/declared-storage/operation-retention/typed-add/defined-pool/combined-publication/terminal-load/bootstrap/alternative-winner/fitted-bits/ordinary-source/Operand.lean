import Patchelf.CLI.Flags
import EntryCore
open Patchelf Elf ClassView CLI EntryObservation
def site (src : ByteArray) (delta : Nat) : List Span := (do
  let (_,va,_) ← sample src
  let v ← view src
  let (ls,_) ← InitialLoadTail.activation v src .linuxMain
  let q ← v.runtimeOrigin (some ls) src va 1
  return [Span.mk (q.pos + delta) 1]).toOption.getD []
