import SlotElection
import Patchelf.Elf.Ops.ReplacePath
import Patchelf.Elf.Adapter
open Patchelf.Elf ClassView StoredNeeded VersionSupport.PoolRecords
def main (args : List String) : IO Unit := do
  let [file,request] := args | throw (IO.userError "FILE REQUEST")
  let src ← IO.FS.readBinFile file
  let new ← IO.FS.readBinFile request
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let v ← IO.ofExcept ((Adapter.ofElfFile e).mapError reprStr)
  let some (ix,stop) := exclusivePath? src e v none (some new) | throw (IO.userError "no exclusive range")
  let some pool := e.dynstrIdx >>= (e.sections[·]?) | throw (IO.userError "original section missing")
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source roles missing")
  let area : Span := ⟨pool.offset.val,pool.encodedSize⟩
  let mut roles := 0
  for (page,rs) in s.worlds do
    for r in rs do
      let ⟨entries,_⟩ ← IO.ofExcept (ready s.view src r new area ix (stop-ix))
      roles := roles+1
      IO.println s!"page={page} pht={r.phtOrigin} providers={entries.length} records={(entries.map (fun e => e.reads.length)).sum}"
  unless roles == 10 do throw (IO.userError "expected ten original roles")
