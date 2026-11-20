import NeededSourcePlan
import Patchelf.CLI.Flags

namespace Patchelf.Research.NeededPublic
open Elf CLI

/-- Ordinary trailing ownership and unchanged program-role selection on the input.
    The validator and DYNAMIC word resources are separate source obligations. -/
structure FileResources (src : ByteArray) (pe : ParsedElf) : Prop where
  parsed : parse src = .ok pe
  type : pe.elf.header.objType = 2 ∨ pe.elf.header.objType = 3
  runtime : pe.elf.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true
  cache : pe.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none
  programs : (pathProgramReads src pe.elf).isEmpty = true
  body : (FileTrailer.split src pe.elf).body = src
  emptyHoles : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true

def fileFacts (src : ByteArray) : Except String {pe // FileResources src pe} := do
  let ⟨pe,parsed⟩ ← StoredNeeded.marked ((parse src).mapError (fun e => reprStr e))
  have old : parse src = .ok pe := by
    cases h : parse src <;> simp_all [Except.mapError]
  let e := pe.elf
  if ty : e.header.objType = 2 ∨ e.header.objType = 3 then
    if runtime : e.phdrs.any (·.type == Layout.PhType.PT_DYNAMIC) = true then
      if cache : e.findIdxByName ResolutionCache.sectionName.toUTF8 = none then
        if roles : (pathProgramReads src e).isEmpty = true then
          let parts := FileTrailer.split src e
          if body : parts.body = src then
            if holes : (parts.holes.filter (FileTrailer.hasData src)).isEmpty = true then
              return ⟨pe,old,ty,runtime,cache,roles,body,holes⟩
  throw "source requires cache, retained program or trailer transport"

theorem restore_full (src : ByteArray) (pe : ParsedElf) (out : ByteArray)
    (body : (FileTrailer.split src pe.elf).body = src)
    (noHoles : ((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty = true) :
    FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) out = .ok out := by
  have holes : (((FileTrailer.split src pe.elf).holes.filter (FileTrailer.hasData src)).isEmpty &&
      ((FileTrailer.split src pe.elf).body.size == src.size)) = true := by rw [body, noHoles]; simp
  unfold FileTrailer.restore
  by_cases same : (out == (FileTrailer.split src pe.elf).body) = true
  · rw [if_pos same]
    rw [body] at same
    change (out.data == src.data) = true at same
    exact congrArg Except.ok (ByteArray.ext (eq_of_beq same)).symm
  · rw [if_neg same]
    change (if _ then _ else _) = _
    rw [if_pos holes]
    rfl

theorem FileResources.restore (r : FileResources src pe) (out : ByteArray) :
    FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) out = .ok out :=
  restore_full src pe out r.body r.emptyHoles

end Patchelf.Research.NeededPublic
