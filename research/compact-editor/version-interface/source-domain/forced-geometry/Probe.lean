import ForcedGeometry
open Editor Header Dynamic
open private image Image Image.pool Image.strtab Image.active Row.tag Image.references Image.editReads pathRetirement assign from Editor.Dynamic

def main (args : List String) : IO Unit := do
  for d in args do
    let original ← IO.FS.readBinFile (d++"/original.so")
    let wanted ← IO.FS.readBinFile (d++"/path")
    let mid ← IO.FS.readBinFile (d++"/mid.so")
    let request := setSearchPath true wanted
    let v ← IO.ofExcept (image original)
    let rs ← IO.ofExcept (Image.references v original)
    let support ← IO.ofExcept (Image.editReads v original rs request)
    let [(offset,raw)] ← IO.ofExcept (pathRetirement v original support.2 rs request false) | throw (IO.userError "expected one pool assignment")
    let (_,[(pos,_)]) ← IO.ofExcept (assign (format original) (emit (Image.pool v) [(offset,raw)]) rs request false) | throw (IO.userError "expected one tag assignment")
    let poolPos := (Image.strtab v).file.pos+offset
    let some answer := ForcedGeometry.certify original pos 15 poolPos raw | throw (IO.userError "geometry refused")
    unless emit original (ForcedGeometry.writes original pos 15 poolPos raw) == mid do throw (IO.userError "ordinary SET produced different bytes")
    for (description,rejected) in [("DT_NULL",(ForcedGeometry.certify original pos 0 poolPos raw).isNone),
        ("misaligned",(ForcedGeometry.certify original (pos+1) 15 poolPos raw).isNone),
        ("source pointer owner",(ForcedGeometry.certify original pos 5 poolPos raw).isNone),
        ("overlap",(ForcedGeometry.certify original pos 15 pos raw).isNone)] do
      unless rejected do throw (IO.userError s!"accepted {description}")
    let tags := (Image.active answer.after).map Row.tag
    IO.println s!"{d}: NEEDED={tags.count 1} RPATH={tags.count 15} RUNPATH={tags.count 29} tag@{pos} pool@{poolPos}+{raw.size}"
