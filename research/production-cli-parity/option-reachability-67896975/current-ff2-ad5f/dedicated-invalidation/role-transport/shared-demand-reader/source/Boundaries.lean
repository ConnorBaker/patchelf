import ProjectChangedGroup
open Patchelf Elf ClassView StoredNeeded MappedRequirements
private def layer (s : Span) (off : Nat) : LoadPages := ⟨s,off,⟨0,0⟩,true,true⟩
private def run (src : ByteArray) := do
  let v ← view src
  let sec ← v.section src ".gnu.version_r"
  let strings ← v.section src ".dynstr"
  let pool := StringTable.mk (strings.file.bytes src)
  let a := sec.addr
  let pos := sec.file.pos
  let len := sec.file.len
  let whole := [layer ⟨a,len⟩ pos]
  let split := [layer ⟨a,8⟩ pos,layer ⟨a+8,len-8⟩ (pos+8)]
  let old ← readDemandChain v src whole pool a
  let good ← readDemandChain v src split pool a
  let equivalent := (old.map (fun (e : DemandEntry) => (e.address,e.provider,e.occurrences,e.reads))) ==
    (good.map (fun (e : DemandEntry) => (e.address,e.provider,e.occurrences,e.reads)))
  let valid : Licensed src [] [] := ⟨by simp, by simp⟩
  let read (va : Nat) := (MixedStorage.chunk v src [] split valid va).map Subtype.val
  let result := Trial.demandWith v.format src.size read pool a
  let unreachable (va : Nat) : Except String ByteArray := if va==a+len then .error "unobserved address" else v.runtimeBytes (some whole) src va 16
  let stored := Trial.demandWith v.format src.size unreachable pool a
  return (len,old.length, equivalent, result.map List.length, (readChain v src split pool a).map List.length,
    stored.map List.length,(read a).isOk,(v.runtimeBytes (some split) src a 16).isOk)
def main (files : List String) : IO Unit := do
  for f in files do IO.println (repr (run (←IO.FS.readBinFile f)))
