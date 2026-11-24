import OriginalDirectory
import GrowthShape
open Editor Header Dynamic FileReading
open private Image Image.load Image.strtab Image.pool Image.references Image.editReads image assign from Editor.Dynamic

def testDirectory (root tag : String) : IO Unit := do
  let d := root++"/"++tag
  let src ← IO.FS.readBinFile (d++"/mid.so")
  let name ← IO.FS.readFile (d++"/new")
  let expected ← IO.FS.readBinFile (d++"/seq.so")
  let v ← IO.ofExcept (image src)
  let refs ← IO.ofExcept (Image.references v src)
  let old := "librelocanswer.so.1".toUTF8
  unless (TableTransport.originalDirectory src old name.toUTF8).isSome do throw (IO.userError "full source package law failed")
  let req := replaceNeeded [(old,name.toUTF8)]
  let (support,spans) ← IO.ofExcept (Image.editReads v src refs req)
  let (pool,ix) ← IO.ofExcept (assign (format src) (Image.pool v) refs req false)
  let some moved := TailGrowth.fromRoom v src pool support spans | throw (IO.userError "original free tail unavailable")
  let ws := ix++moved.val
  let p := Image.load v
  let f := format src
  let original ← IO.ofExcept (readDirectory src)
  let mapping := fun ps => TableTransport.mapping ps p (Image.strtab v) pool.size
  let other := {p with base := p.base+1, va := p.file.stop, extent := 1}
  let next := {other with va := p.file.stop+pool.size}
  unless (mapping original.1.2).isSome && (mapping (original.1.2.push other)).isNone &&
      (mapping (original.1.2.push next)).isSome do throw (IO.userError "original LOAD election failed")
  let target := TableTransport.proposal v pool.size original
  let reader ← IO.ofExcept (readDirectory expected)
  unless decide (target = reader) && emit src ws == expected && (TableTransport.directories src ws pool.size).isSome do
    throw (IO.userError "actual public midpoint does not produce the two nominated directories")
  let wrongAlignment := ws++[f.putWord p.base (f.rowAlignment true) (p.alignment+1)]
  let oldPhysical := p.base + f.rowAddress true + f.width
  let ignoredField := ws++[f.putWord oldPhysical 0 98765432]
  unless (TailGrowth.rowStorage src wrongAlignment v pool old (Image.pool v).size).isSome &&
      (TableTransport.directories src wrongAlignment pool.size).isNone &&
      (TableTransport.directories src ignoredField pool.size).isSome do
    throw (IO.userError "alignment and unobserved physical address did not distinguish field transport")
  unless (TableTransport.directories src ws (pool.size+1)).isNone do throw (IO.userError "wrong original request length admitted")
  let hole := p.file.stop
  let busy := src.set! hole 1
  let v' ← IO.ofExcept (image busy)
  let rs' ← IO.ofExcept (Image.references v' busy)
  let (spans',c) ← IO.ofExcept (Image.editReads v' busy rs' req)
  unless (TailGrowth.fromRoom v' busy pool spans' c).isNone do throw (IO.userError "occupied original tail admitted")
  IO.println s!"{tag}: size={src.size} pool={pool.size} PHT={target.1.2.size} SHT={target.2.2.size} LOAD@{p.base} STRTAB@{(Image.strtab v).base} tail={hole}; exact/full, wrong-align, ignored-physical, wrong-length, occupied-tail, overlapping/adjacent LOAD passed"
#eval show IO Unit from do
  for root in ["GROWTH_CASES","GROWTH_EARLIER"] do
    for tag in ["default-fresh","single-fresh"] do
      testDirectory (← IO.getEnv root).get! tag
