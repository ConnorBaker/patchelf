import NoteMemoryView
import Patchelf.Elf.ResolutionCache

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ResolutionCache

def main (args : List String) : IO Unit := do
  let [active,inactive] := args | throw (IO.userError "expected active and inactive file")
  let live ← IO.FS.readBinFile active
  let src ← IO.FS.readBinFile inactive
  let v ← IO.ofExcept (ClassView.view live)
  let [ref] ← IO.ofExcept (v.runtimeCacheNotes live) | throw (IO.userError "expected one live note")
  let desc := ref.descriptor.bytes live
  let e ← IO.ofExcept ((Patchelf.Elf.parse src).mapError reprStr)
  let some (idx,none) ← IO.ofExcept (cacheOwner src e.elf) | throw (IO.userError "expected named dormant owner")
  let (v,p) ← IO.ofExcept (dormant src e.elf idx desc)
  let areas ← IO.ofExcept (runtimeNoteAreas v src.size (activatedProgram v src p.row p.size))
  let old ← IO.ofExcept (runtimeNoteAreas v src.size (fun j => v.format.field src v.format.program (v.phBase j)))
  let retained := fun (xs : List RuntimeNoteArea) => xs.filter (·.segment != p.row)
  unless retained old == retained areas do throw (IO.userError "retained NOTE windows differ on the source")
  let reads := p.note.descriptor :: areas.map (·.area)
  let licensed := decide (StoredNeeded.Licensed src (p.writes v) reads)
  let f ← IO.ofExcept (identify src)
  unless f == v.format do throw (IO.userError "format mismatch")
  let frame := DormantFrame.footprint src f
  let tables := decide (StoredNeeded.Licensed src (p.writes v) frame)
  let disjoint := !v.ehdr.overlaps v.pht && !v.ehdr.overlaps v.sht && !v.sht.overlaps v.pht
  unless tables && licensed && disjoint && v.format == ⟨true,false⟩ && p.row < v.segments.size &&
      (p.word v).within src.size && p.size < 2^64 do throw (IO.userError "unqualified source")
  IO.println s!"source row={p.row}, field={((p.word v).pos,(p.word v).len)}, size={p.size}, descriptor={desc.size}, reads={reads.length}, licensed={licensed}, tableSlices={frame.length}, tableLicense={tables}, existingWindows={(retained old).length}"
