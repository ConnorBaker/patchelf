import ReplacementRun
import BareActions
import Hole
open Patchelf Elf CLI ClassView
namespace EnrolledFile
private theorem pureIO (x : α) (k : α → IO β) : (pure x >>= k : IO β) = k x := rfl
attribute [local irreducible] flagRunActions restorePathOutput validateBytes
theorem ordinary (pairs : List StoredNeeded.Names) (dest : String) (files : Array String) (opts : Options)
    (src out : ByteArray) (pe po : ParsedElf) (frame : List Span)
    (split : (FileTrailer.split src pe.elf).body=src)
    (run : (flagRunActions (args pairs dest files) opts false false (some frame)).run (start src pe) = pure ((),finish out po))
    (restored : FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) out=.ok out)
    (changed : out ≠ src) (valid : validateBytes out=.ok ()) :
    ordinaryPathBody (args pairs dest files) opts src false pe (some frame)=pure out := by
  let a := args pairs dest files
  have whole : (pe.elf.header.machine == 183 && pe.elf.header.objType == 3 &&
      ((a.bytesValue "--set-soname").isSome || (!false && !a.ordinaryPathSet && (a.pathValue "--set-rpath").isSome)))=false := by
    have s : a.bytesValue "--set-soname"=none := rfl
    have p : a.pathValue "--set-rpath"=none := rfl
    simp only [s,p,Option.isSome_none,Bool.and_false,Bool.or_self]
  have r : a.has "--no-clobber-old-sections"=false := rfl
  have noin : a.renames.isEmpty=true := rfl
  have finish' : (finish out po).bytes=out := rfl
  have notes : (finish out po).notes=none := rfl
  have rest := restoreIO a opts changed restored
  change (flagRunActions a opts false false (some frame)).run (start src pe)=_ at run
  change ordinaryPathBody a opts src false pe (some frame)=_
  unfold ordinaryPathBody
  simp only [whole,r,Bool.false_eq_true,if_false,split]
  rw [run]
  simp only [pureIO,Bool.false_and,Bool.false_eq_true,if_false,rest,noin,Bool.not_true,valid]
  split <;> rfl
end EnrolledFile
