import Editor.Dynamic
import Batteries.Tactic.OpenPrivate

namespace Editor.Dynamic
open Header (Entry Area)
open private E require unique mapped from Editor.Dynamic

/-- The source has one file owner and virtual owner, with the same affine origin
    and readable effective pages. All fields refer to the original directory. -/
structure Origin (ps : Array Entry) (file : Area) (va : Nat) (owner : Entry) : Prop where
  fileOnly : ((ps.toList.filter (·.kind == 1)).filter fun p => p.file.overlaps file) = [owner]
  memoryOnly : (ps.toList.filter fun p => p.kind == 1 && (Area.mk va file.len).overlaps ⟨p.va,p.extent⟩) = [owner]
  initialized : (Area.mk owner.va owner.file.len).covers ⟨va,file.len⟩
  fits : owner.file.len ≤ owner.extent
  fileCovered : owner.file.covers file
  read : owner.info &&& 4 != 0
  same : owner.file.pos+(va-owner.va) = file.pos
  pages : Header.pageSizes.all fun q => !Header.compatible ps q ||
    Header.filePagesWith ps q (fun flags => flags &&& 4 != 0) file.pos va file.len

end Editor.Dynamic
