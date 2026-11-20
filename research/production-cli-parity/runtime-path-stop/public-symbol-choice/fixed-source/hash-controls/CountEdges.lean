import GeneralCounts
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.RuntimePathStop Patchelf.Elf.StoredNeeded
def main (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile args.head!
  let v ← IO.ofExcept (view b)
  let ⟨pg,layers,origins⟩ := (← IO.ofExcept (phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both)).head!
  let (_,r) ← IO.ofExcept (v.mappedDynamic b layers origins.head!)
  let addr ← IO.ofExcept (dynamicValue r 7 "ambiguous" "absent")
  let sz ← IO.ofExcept (dynamicValue r 8 "ambiguous" "absent")
  let table ← IO.ofExcept (v.runtimeOrigin (some layers) b addr sz)
  let go (label : String) (pos : Nat) (w : UInt8) := do
    let ws : Words := [(⟨pos,1⟩,⟨#[w]⟩)]
    let q := r.filter fun x => x.1 != 15 && x.1 != 29
    let src := v.runtimeNameCounts64 b layers r
    let dst := v.runtimeNameCounts64 (emit b ws) layers q
    let qual := generalCounts v b ws layers r
    IO.println s!"{label} {pg} {pos} {qual.isOk} {repr src} {repr dst}"
  let addr0 := table.pos+16
  go "same addend byte" addr0 b[addr0]!
  go "different addend byte" addr0 (b[addr0]! ^^^ 1)
  let recs := table.bytes b
  let i := ((List.range (recs.size/24)).find? fun i =>
    let info := v.format.read recs (24*i+8) 8
    (info >>> 32) == 54 && !([0,256,1027,1032] : List Nat).contains (info%2^32)).getD 0
  let sym := table.pos+24*i+12
  go "different elected ordinal" sym 60
