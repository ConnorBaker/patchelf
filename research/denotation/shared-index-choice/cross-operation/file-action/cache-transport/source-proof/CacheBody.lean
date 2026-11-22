import CacheRun
import CacheActions
import Hole
open Patchelf Elf CLI ClassView
open EnrolledFile ResolutionCache.Phases
namespace CacheFile
private theorem pureIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
attribute [local irreducible] flagRunActionsFor restorePathOutput validateBytes
theorem ordinary (pairs : List StoredNeeded.Names) (dest : String) (files : Array String) (opts : Options)
    (src out : ByteArray) (pe po : ParsedElf) (frame : List Span) (cb : ReplacementTransport) (ids : List ObjectId) (note : NoteFrame)
    (split : (FileTrailer.split src pe.elf).body=src)
    (run : (flagRunActionsFor (args pairs dest files) opts false false (some frame) (some cb)).run (initialPathState src pe) = pure (some ids,live out po note))
    (restored : FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) out=.ok out)
    (changed : out ≠ src) (valid : validateBytes out=.ok ()) (notes : note.check out=.ok ()) :
    ordinaryPathBodyFor (args pairs dest files) opts src false pe (some frame) (some cb)=pure (out,some ids) := by
  let a := args pairs dest files
  have whole : (pe.elf.header.machine == 183 && pe.elf.header.objType == 3 &&
      ((a.bytesValue "--set-soname").isSome || (!false && !a.ordinaryPathSet && (a.pathValue "--set-rpath").isSome)))=false := by
    have s : a.bytesValue "--set-soname"=none := rfl
    have p : a.pathValue "--set-rpath"=none := rfl
    simp only [s,p,Option.isSome_none,Bool.and_false,Bool.or_self]
  have r : a.has "--no-clobber-old-sections"=false := rfl
  have noin : a.renames.isEmpty=true := rfl
  have ok : IO.ofExcept (Except.ok (ε:=String) ())=pure () := rfl
  have rest := restoreIO a opts changed restored
  change (flagRunActionsFor a opts false false (some frame) (some cb)).run (initialPathState src pe)=_ at run
  change ordinaryPathBodyFor a opts src false pe (some frame) (some cb)=_
  unfold ordinaryPathBodyFor
  simp only [whole,r,Bool.false_eq_true,if_false,split]
  rw [run]
  simp only [pureIO,Bool.false_and,Bool.false_eq_true,if_false,rest,noin,Bool.not_true,valid,notes,ok]
  split <;> rfl
end CacheFile
