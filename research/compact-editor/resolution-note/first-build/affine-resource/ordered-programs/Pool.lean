import Resource
open Affine Editor Header Dynamic
open private Image image Image.references Image.editReads Image.strtab Image.pool pathRetirement assign from Editor.Dynamic
def main : List String → IO Unit
  | [i,o,p] => do
    let src ← IO.FS.readBinFile i
    let out ← IO.FS.readBinFile o
    let path ← IO.FS.readBinFile p
    let ((pt,ps),(st,ss)) ← IO.ofExcept (readDirectory src)
    let v ← IO.ofExcept (image src)
    let refs ← IO.ofExcept (Image.references v src)
    let req := setSearchPath false path
    let resources ← IO.ofExcept (Image.editReads v src refs req)
    let cleaned ← IO.ofExcept (pathRetirement v src resources.2 refs req false)
    let (pool,_) ← IO.ofExcept (assign (format src) (emit (Image.pool v) cleaned) refs req false)
    let md := [⟨0,(format src).headerSize⟩,pt,st]
    let c ← IO.ofExcept (fromOriginal src pool.size ps ss md resources.1 resources.2 (Image.strtab v).alignment none none)
    let (pos,_,ws) := c.layout.realize src pool ps.size none
    let (_,rows) ← IO.ofExcept (Section.rows (emit src ws) true)
    let (final,after) ← IO.ofExcept (Section.rows out true)
    unless (← IO.ofExcept (printPath? out)) == some path && rows.toList.map (·.kind) == after.toList.map (·.kind) &&
      final.pos == c.layout.off && (Area.mk pos pool.size).bytes out == pool do throw (IO.userError "fresh RUNPATH and placed pool disagree")
    IO.println s!"RUNPATH {path.size}, LOAD={c.layout.segVa}, bytes={pos}+{pool.size}, active PHT {rows.size}"
  | _ => throw (IO.userError "expected source, output and requested path")
