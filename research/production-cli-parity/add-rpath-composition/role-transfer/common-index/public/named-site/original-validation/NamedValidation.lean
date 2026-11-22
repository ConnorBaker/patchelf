import StoredSource
import StoredWire
open Patchelf.Elf Patchelf.CLI
namespace RoleAppend
attribute [local instance] ClassView.byteArrayLawfulBEq

structure TypedNames (out : ByteArray) (original : ElfFile) (wanted : ByteArray)
    extends PackageRpath.Wire.Model out where
  runpath : Run.dynStrings parsed.elf .runpath = .ok [wanted]
  rpath : Run.dynStrings parsed.elf .rpath = .ok []
  dependencies : ∀ t ∈ [DynTag.needed,.soname], ∃ names,
    Run.dynStrings original t = .ok names ∧ Run.dynStrings parsed.elf t = .ok names

private def expected (read : Except String (List ByteArray)) (wanted : List ByteArray) :
    Except String (PLift (read = .ok wanted)) := do
  let ⟨actual,h⟩ ← StoredNeeded.marked read
  if same : actual == wanted then return ⟨(eq_of_beq same) ▸ h⟩
  else throw "projected named path or dependency strings disagree"

/-- The named CLI reader runs on the original typed image with its locally
    projected DYNAMIC rows. Its equality to the fresh emitted parse is erased. -/
def typedNames (src : ByteArray) (r : Receipt src arg out) :
    Except String (TypedNames out r.elf r.named) := do
  let model ← PackageRpath.Wire.sourceModel src r.words
  let final : PackageRpath.Wire.Model out := r.emitted ▸ model
  let read := fun tag => Run.dynStrings final.parsed.elf tag
  let ⟨needed,hn⟩ ← StoredNeeded.marked (Run.dynStrings r.elf .needed)
  let ⟨soname,hs⟩ ← StoredNeeded.marked (Run.dynStrings r.elf .soname)
  let ⟨hr⟩ ← expected (read .runpath) [r.named]
  let ⟨hp⟩ ← expected (read .rpath) []
  let ⟨hd⟩ ← expected (read .needed) needed
  let ⟨ho⟩ ← expected (read .soname) soname
  return ⟨final,hr,hp,by
    intro tag member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨needed,hn,hd⟩
    · exact ⟨soname,hs,ho⟩⟩

end RoleAppend
#print axioms RoleAppend.typedNames
