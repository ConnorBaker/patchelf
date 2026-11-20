import TypedReference
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI NixReference
namespace Patchelf.Research.FittingSlot

def cleanupResource (src text : ByteArray) (e : ElfFile) (opts : Options)
    (obsolete live : ByteArray) :
    Except String (PLift (∃ out,
      replacePathRowsBytes opts src e text = .ok (.bytes out) ∧
      query out obsolete = false ∧ query out live = true)) := do
  let some a := original src text e opts.forceRpath | throw "original outside typed fitting family"
  let some wire := physical a | throw "original outside physical fitting family"
  if valid : Licensed src a.words [] then
    let covered ← qualify src a.words obsolete []
    if width : live.size = 32 then
      if present : query (rewritePathRange (a.span.bytes src) 0 (a.stop-a.start) text) live = true then
        return ⟨by
          obtain ⟨out,run,absent,retained,_⟩ := wire.down.references a valid covered.down width present
          exact ⟨out,run,absent,retained⟩⟩
      else throw "intentional reference missing from planned source word"
    else throw "live reference must contain 32 bytes"
  else throw "source scalar assignments are incompatible"
end Patchelf.Research.FittingSlot
#print axioms Patchelf.Research.FittingSlot.cleanupResource
